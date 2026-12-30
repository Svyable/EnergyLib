-- SPDX-License-Identifier: 0BSD
module
import EnergyLib.Dispatch.RampTree

#print axioms EnergyLib.Dispatch.RampTree.Tree
#print axioms EnergyLib.Dispatch.RampTree.Tree.window
#print axioms EnergyLib.Dispatch.RampTree.Tree.fork
#print axioms EnergyLib.Dispatch.RampTree.Tree.ramp
#print axioms EnergyLib.Dispatch.RampTree.viable
#print axioms EnergyLib.Dispatch.RampTree.Band
#print axioms EnergyLib.Dispatch.RampTree.Band.mk
#print axioms EnergyLib.Dispatch.RampTree.Band.lower
#print axioms EnergyLib.Dispatch.RampTree.Band.upper
#print axioms EnergyLib.Dispatch.RampTree.Band.valid
#print axioms EnergyLib.Dispatch.RampTree.accepts
#print axioms EnergyLib.Dispatch.RampTree.intersect
#print axioms EnergyLib.Dispatch.RampTree.preimageBand
#print axioms EnergyLib.Dispatch.RampTree.band
#print axioms EnergyLib.Dispatch.RampTree.accepts_intersect
#print axioms EnergyLib.Dispatch.RampTree.leastNext
#print axioms EnergyLib.Dispatch.RampTree.leastNext_sound
#print axioms EnergyLib.Dispatch.RampTree.accepts_preimage
#print axioms EnergyLib.Dispatch.RampTree.viable_iff
#print axioms EnergyLib.Dispatch.RampTree.exists_viable_iff
#print axioms EnergyLib.Dispatch.RampTree.next_iff
#print axioms EnergyLib.Dispatch.RampTree.runs
#print axioms EnergyLib.Dispatch.RampTree.runs_iff
#print axioms EnergyLib.Dispatch.RampTree.advance_notice
#print axioms EnergyLib.Dispatch.RampTree.target
#print axioms EnergyLib.Dispatch.RampTree.target_iff
#print axioms EnergyLib.Dispatch.RampTree.informed_feasible
#print axioms EnergyLib.Dispatch.RampTree.uninformed_iff
#print axioms EnergyLib.Dispatch.RampTree.boundary_unique
#print axioms EnergyLib.Dispatch.RampTree.pathwise_gap
