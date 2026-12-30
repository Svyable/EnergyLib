-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.StorageOperations
public import EnergyLib.Foundations.Efficiency
public import EnergyLib.Foundations.Units

/-!
# Heat-pump demand served by a retained thermal reserve

Stored thermal energy and useful heat are measured in kWh thermal. Purchased
electricity is kWh electric. A prescribed heat-pump coefficient of performance
(COP) converts between them; it is not restricted to a fraction. The native
storage step tracks thermal discharge conversion and standing loss. Both
thermal discharge and electric input have prescribed constant power limits
over a nonnegative interval duration.

This is a one-interval service certificate with supplied thermal stock and
parameters, not a temperature/dynamic building model, a heat-pump sizing
recommendation, a device guarantee or a claim about empirical COP.
-/

@[expose] public noncomputable section
namespace EnergyLib.Storage.HeatPump

open EnergyLib.Foundations

/-- Closing stored kWh thermal after retention and a useful thermal discharge. -/
def closingHeat (stock retain usefulDischarge ηd : ℝ) : ℝ :=
  StorageOperations.storageStep stock retain
    (StorageOperations.storedIncrement 0 usefulDischarge 1 ηd)

/-- Grid-independent useful heat that can leave the store while preserving its
specified closing thermal floor. A negative value indicates insufficient
retained stock even before any withdrawal. -/
def availableHeat (stock retain floor ηd : ℝ) : ℝ :=
  ηd * (retain * stock - floor)

/-- Native storage balance gives exactly the discharge headroom. -/
theorem closing_floor_iff {stock retain q ηd floor : ℝ}
    (hηd : 0 < ηd) :
    floor ≤ closingHeat stock retain q ηd ↔
      q ≤ availableHeat stock retain floor ηd := by
  unfold closingHeat availableHeat StorageOperations.storageStep
    StorageOperations.storedIncrement
  simp only [mul_zero, zero_sub]
  constructor
  · intro h
    have hq : q / ηd ≤ retain * stock - floor := by linarith only [h]
    have hm := (div_le_iff₀ hηd).mp hq
    nlinarith only [hm]
  · intro h
    have hq : q / ηd ≤ retain * stock - floor := by
      apply (div_le_iff₀ hηd).mpr
      nlinarith only [h]
    linarith only [hq]

/-- Maximum useful thermal withdrawal respecting demand, discharge power and
retained stock. Nonnegativity requires the supplied baseline floor condition. -/
def thermalLimit (d stock retain floor ηd thermalPower hours : ℝ) : ℝ :=
  min d (min (Units.energyFromPower thermalPower hours)
    (availableHeat stock retain floor ηd))

/-- Smallest thermal withdrawal that compensates for the heat pump's electric
power ceiling. -/
def thermalNeed (d cop electricPower hours : ℝ) : ℝ :=
  max 0 (d - cop * Units.energyFromPower electricPower hours)

/-- Residual electric kWh after a chosen useful thermal withdrawal. -/
def electricInput (d q cop : ℝ) : ℝ :=
  Efficiency.thermalCOPInput (d - q) cop

/-- Actual heat service: native discharge limit and reserve floor, electric
input limit, and useful-heat balance. -/
def feasible (d stock retain floor ηd thermalPower electricPower hours cop
    q e : ℝ) : Prop :=
  StorageOperations.dischargeLimit q thermalPower hours ∧
  floor ≤ closingHeat stock retain q ηd ∧
  0 ≤ e ∧ e ≤ Units.energyFromPower electricPower hours ∧
  q + cop * e = d

/-- Complete feasible interval for thermal withdrawal, and the unique
matching electrical input. -/
theorem feasible_iff {d stock retain floor ηd thermalPower electricPower hours
    cop q e : ℝ} (hηd : 0 < ηd) (hcop : 0 < cop) :
    feasible d stock retain floor ηd thermalPower electricPower hours cop q e ↔
      q ∈ Set.Icc (thermalNeed d cop electricPower hours)
        (thermalLimit d stock retain floor ηd thermalPower hours) ∧
      e = electricInput d q cop := by
  unfold feasible thermalNeed thermalLimit electricInput Efficiency.thermalCOPInput
    StorageOperations.dischargeLimit
  rw [closing_floor_iff hηd]
  constructor
  · rintro ⟨⟨hq, hqp⟩, hs, he, hep, hb⟩
    have hqD : q ≤ d := by
      have hm := mul_nonneg hcop.le he
      linarith only [hb, hm]
    have hqL : d - cop * Units.energyFromPower electricPower hours ≤ q := by
      have hm := mul_le_mul_of_nonneg_left hep hcop.le
      linarith only [hb, hm]
    refine ⟨⟨max_le hq hqL, le_min hqD (le_min hqp hs)⟩, ?_⟩
    apply (eq_div_iff (ne_of_gt hcop)).mpr
    nlinarith only [hb]
  · rintro ⟨hq, he⟩
    have hq0 := (max_le_iff.mp hq.1).1
    have hqL := (max_le_iff.mp hq.1).2
    have hqD := (le_min_iff.mp hq.2).1
    have hqP := (le_min_iff.mp (le_min_iff.mp hq.2).2).1
    have hqS := (le_min_iff.mp (le_min_iff.mp hq.2).2).2
    have he0 : 0 ≤ e := by
      rw [he]
      exact div_nonneg (sub_nonneg.mpr hqD) hcop.le
    have heP : e ≤ Units.energyFromPower electricPower hours := by
      rw [he]
      apply (div_le_iff₀ hcop).mpr
      nlinarith only [hqL]
    have heq := (eq_div_iff (ne_of_gt hcop)).mp he
    exact ⟨⟨hq0, hqP⟩, hqS, he0, heP, by nlinarith only [heq]⟩

/-- The physical assumptions imply the upper thermal endpoint is nonnegative. -/
theorem thermalLimit_nonneg {d stock retain floor ηd thermalPower hours : ℝ}
    (hd : 0 ≤ d) (hbase : floor ≤ retain * stock) (hηd : 0 ≤ ηd)
    (hp : 0 ≤ thermalPower) (hh : 0 ≤ hours) :
    0 ≤ thermalLimit d stock retain floor ηd thermalPower hours := by
  unfold thermalLimit Units.energyFromPower availableHeat
  exact le_min hd (le_min (mul_nonneg hp hh) (mul_nonneg hηd (sub_nonneg.mpr hbase)))

/-- An insufficient retained floor is infeasible even before considering heat demand:
clamping negative headroom to zero would hide this obstruction. -/
theorem floor_shortfall_no_feasible {d stock retain floor ηd thermalPower electricPower
    hours cop : ℝ} (hηd : 0 < ηd) (hbad : retain * stock < floor) :
    ¬ ∃ q e, feasible d stock retain floor ηd thermalPower electricPower hours cop q e := by
  rintro ⟨q, e, hf⟩
  have hq := hf.1.1
  have hstock := (closing_floor_iff hηd).mp hf.2.1
  have hneg : availableHeat stock retain floor ηd < 0 :=
    mul_neg_of_pos_of_neg hηd (sub_neg.mpr hbad)
  exact (not_lt_of_ge (hq.trans hstock)) hneg

/-- All heat can be served iff the thermal ceiling plus useful heat from the
electric power envelope reaches demand. The exact lower thermal endpoint
is the deficit of the heat pump's electric envelope. -/
theorem service_exists_iff {d stock retain floor ηd thermalPower electricPower
    hours cop : ℝ} (hηd : 0 < ηd) (hcop : 0 < cop)
    (hU : 0 ≤ thermalLimit d stock retain floor ηd thermalPower hours) :
    (∃ q e, feasible d stock retain floor ηd thermalPower electricPower hours cop q e) ↔
      d ≤ thermalLimit d stock retain floor ηd thermalPower hours +
        cop * Units.energyFromPower electricPower hours := by
  constructor
  · rintro ⟨q, e, hf⟩
    have hq := ((feasible_iff hηd hcop).mp hf).1
    have hl := (le_max_right 0 (d - cop * Units.energyFromPower electricPower hours)).trans hq.1
    linarith only [hl, hq.2]
  · intro h
    let U := thermalLimit d stock retain floor ηd thermalPower hours
    refine ⟨U, electricInput d U cop, (feasible_iff hηd hcop).mpr ⟨?_, rfl⟩⟩
    exact ⟨max_le hU (by linarith only [h]), le_rfl⟩

/-- The maximal thermal withdrawal attains the minimum electric input among
all feasible heat-service dispatches. -/
theorem minimum_electricInput {d stock retain floor ηd thermalPower electricPower
    hours cop : ℝ} (hηd : 0 < ηd) (hcop : 0 < cop)
    (hU : 0 ≤ thermalLimit d stock retain floor ηd thermalPower hours)
    (hcover : d ≤ thermalLimit d stock retain floor ηd thermalPower hours +
      cop * Units.energyFromPower electricPower hours) :
    let U := thermalLimit d stock retain floor ηd thermalPower hours
    feasible d stock retain floor ηd thermalPower electricPower hours cop U
      (electricInput d U cop) ∧
    ∀ q e, feasible d stock retain floor ηd thermalPower electricPower hours cop q e →
      electricInput d U cop ≤ e := by
  dsimp only
  constructor
  · apply (feasible_iff hηd hcop).mpr
    exact ⟨⟨max_le hU (by linarith only [hcover]), le_rfl⟩, rfl⟩
  · intro q e hf
    obtain ⟨hq, he⟩ := (feasible_iff hηd hcop).mp hf
    rw [he]
    unfold electricInput Efficiency.thermalCOPInput
    exact div_le_div_of_nonneg_right (sub_le_sub_left hq.2 d) hcop.le

/-- Electric kWh avoided against the specified all-direct heat baseline.
That baseline is hypothetical if its electric power cap would be exceeded. -/
theorem avoided_electricInput (d q cop : ℝ) :
    Efficiency.thermalCOPInput d cop - electricInput d q cop =
      Efficiency.thermalCOPInput q cop := by
  unfold electricInput Efficiency.thermalCOPInput
  ring

/-- Thermal energy delivered later from a prescribed early electric input:
heat-pump COP is separate from the thermal-store retention/conversion ratio. -/
def thermalRoute (earlyElectric earlyCOP thermalFraction : ℝ) : ℝ :=
  Efficiency.conversionOutput (earlyElectric * earlyCOP) thermalFraction

/-- Heat delivered from the same early electric input routed via an electric
store and then the later heat pump. -/
def electricRoute (earlyElectric lateCOP electricFraction : ℝ) : ℝ :=
  Efficiency.conversionOutput earlyElectric electricFraction * lateCOP

/-- Exact route comparison for matched electric input, without conflating
thermal kWh with electrical kWh or assuming COP is constant. -/
theorem route_preference_iff {q earlyCOP lateCOP thermalFraction electricFraction : ℝ}
    (hq : 0 < q) :
    electricRoute q lateCOP electricFraction ≤ thermalRoute q earlyCOP thermalFraction ↔
      lateCOP * electricFraction ≤ earlyCOP * thermalFraction := by
  unfold electricRoute thermalRoute Efficiency.conversionOutput
  have hLeft : q * electricFraction * lateCOP = q * (lateCOP * electricFraction) := by ring
  have hRight : q * earlyCOP * thermalFraction = q * (earlyCOP * thermalFraction) := by ring
  rw [hLeft, hRight]
  exact ⟨fun h => le_of_mul_le_mul_left h hq,
    fun h => mul_le_mul_of_nonneg_left h hq.le⟩

/-- Thermal output can win despite a worse storage fraction, and changing
only the COPs reverses the comparison. -/
theorem changing_COP_reverses :
    electricRoute 10 2 (9/10) < thermalRoute 10 4 (7/10) ∧
    thermalRoute 10 2 (7/10) < electricRoute 10 4 (9/10) := by
  norm_num [electricRoute, thermalRoute, Efficiency.conversionOutput]

/-- Stock arithmetic alone would allow 2 kWh useful heat, but a 1 kW
thermal power limit over one hour permits only 1 kWh. A 3 kW electric cap
at COP 2 cannot serve 10 kWh heat. A 5 kW cap can. -/
theorem thermal_power_boundary :
    availableHeat 12 (1/2) 2 (1/2) = 2 ∧
    thermalLimit 10 12 (1/2) 2 (1/2) 1 1 = 1 ∧
    (¬ ∃ q e, feasible 10 12 (1/2) 2 (1/2) 1 3 1 2 q e) ∧
    feasible 10 12 (1/2) 2 (1/2) 1 5 1 2 1 (9/2) := by
  refine ⟨by norm_num [availableHeat], by norm_num [thermalLimit, availableHeat,
    Units.energyFromPower], ?_, ?_⟩
  · rw [service_exists_iff (d := 10) (stock := 12) (retain := 1/2) (floor := 2)
      (thermalPower := 1) (electricPower := 3) (hours := 1)
      (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 2)
      (by norm_num [thermalLimit, availableHeat, Units.energyFromPower])]
    norm_num [thermalLimit, availableHeat, Units.energyFromPower]
  · norm_num [feasible, closingHeat, StorageOperations.dischargeLimit,
      StorageOperations.storageStep, StorageOperations.storedIncrement, Units.energyFromPower]

end EnergyLib.Storage.HeatPump
