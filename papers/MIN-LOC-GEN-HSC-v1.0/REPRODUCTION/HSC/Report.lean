/-
  Report entry point: prints the full statements of the central theorems and their axioms.
  Compiled in a fresh process after all modules; output is the kernel/axiom log.
-/
import HSC.Main
import HSC.Checks
import HSC.Bridge

open HSC

/-! ### Contract objects -/
#print HSC.firesB
#print HSC.step
#print HSC.run
#print HSC.Cnt
#print HSC.readout
#print HSC.nxt
#print HSC.prv
#print HSC.SC
#print HSC.OrbitCert
#print HSC.RawSC
#print HSC.Sym
#print HSC.refl
#print HSC.seed0
#print HSC.Differs
#print HSC.BlindAt
#print HSC.FirstAt
#print HSC.Visible
#print HSC.IsNmin
#print HSC.IsNeventual

/-! ### Central theorems -/
#check @HSC.HSC_blind
#check @HSC.HSC_causal
#check @HSC.HSC_attain
#check @HSC.HSC_exact
#check @HSC.HSC_scale_minima
#check @HSC.HSC_main
#check @HSC.HSC_main_raw
#check @HSC.HSC_main_fin
#check @HSC.raw_iff_sc
#check @HSC.main_bound
#check @HSC.B_bound
#check @HSC.attain_counts
#check @HSC.split_from_dynamics
#check @HSC.walk_from_dynamics
#check @HSC.HSC_blind_P2route
#check @HSC.l3_reached
#check @HSC.l2_divergence
#check @HSC.P2_observationBound

#print axioms HSC.HSC_blind
#print axioms HSC.HSC_causal
#print axioms HSC.HSC_attain
#print axioms HSC.HSC_exact
#print axioms HSC.HSC_scale_minima
#print axioms HSC.HSC_main
#print axioms HSC.HSC_main_raw
#print axioms HSC.HSC_main_fin
#print axioms HSC.raw_iff_sc
#print axioms HSC.sc_of_raw
#print axioms HSC.raw_of_sc

/-! ### Dependency lemmas (F0–F4) -/
#print axioms HSC.persist
#print axioms HSC.homogeneous_blind
#print axioms HSC.walk_step
#print axioms HSC.walk_iter
#print axioms HSC.walk_cycle
#print axioms HSC.iso
#print axioms HSC.l2
#print axioms HSC.causal_diff
#print axioms HSC.causal_cnt
#print axioms HSC.transport
#print axioms HSC.cut
#print axioms HSC.no_entry
#print axioms HSC.retention
#print axioms HSC.origin
#print axioms HSC.B_bound
#print axioms HSC.main_bound
#print axioms HSC.hsc_blind_cnt
#print axioms HSC.inv_iter
#print axioms HSC.attain_counts
#print axioms HSC.seed0_sym
#print axioms HSC.firstAt_unique
#print axioms HSC.visible_iff_firstAt
#print axioms HSC.nmin_unique
#print axioms HSC.neventual_unique
#print axioms HSC.panels_nonempty

/-! ### P2 bridge -/
#print axioms HSC.P2_nestedCapacity
#print axioms HSC.P2_observationBound
#print axioms HSC.split_step
#print axioms HSC.split_from_dynamics
#print axioms HSC.walk_one
#print axioms HSC.walk_from_dynamics
#print axioms HSC.HSC_blind_P2route
#print axioms HSC.l3_reached
#print axioms HSC.l2_divergence

/-! ### Checks -/
#print axioms HSC.sc_instance
#print axioms HSC.raw_instance
#print axioms HSC.instance_blind_N5
#print axioms HSC.instance_first_N6
#print axioms HSC.boundary_first_difference
#print axioms HSC.boundary_values
#print axioms HSC.wrong_nmin
#print axioms HSC.wrong_blind_at_threshold
#print axioms HSC.wrong_horizon
#print axioms HSC.l3_witness
#print axioms HSC.ce_b2_2_trace
#print axioms HSC.r16_sentence_refuted
#print axioms HSC.fwd_contra
#print axioms HSC.sc_side_instance
#print axioms HSC.side_instance_blind_N5
