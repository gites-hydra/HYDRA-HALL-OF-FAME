/-
  Checks (separate module): non-vacuity of SC, a boundary instance, negative controls of a
  wrong threshold, and semantic replays of two recorded P2/R16 traces (L3 gap witness and
  CE-B2-2) under this module's semantics. `decide` is used only on closed finite facts.
-/
import HSC.Main

namespace HSC

/-! ## Concrete SC instance: f = (1,2,3,4,3), a = 0, c = 4, k = 4, τ = 3, L = 2 (q = 5) -/

def f5 : Fin 5 → Fin 5 := fun j => ([1, 2, 3, 4, 3] : List (Fin 5)).getD j.val 0
def dxL : Fin 5 → Dir := fun _ => .L
def dyR : Fin 5 → Dir := fun j => if j.val = 0 then .R else .L

theorem f5_iter : iter f5 0 0 = 0 ∧ iter f5 1 0 = 1 ∧ iter f5 2 0 = 2 ∧ iter f5 3 0 = 3 ∧
    iter f5 4 0 = 4 ∧ iter f5 5 0 = 3 := by decide

/-- non-vacuity: the certificate SC holds for this instance (L3-gap family of P2) -/
theorem sc_instance : SC f5 dxL dyR 0 4 3 2 where
  nofix := by decide
  hxa := rfl
  hya := rfl
  same := by decide
  orbit := ⟨by decide, by decide, fun i j hi hj h => by
      have key : ∀ i, i < 5 → ∀ j, j < 5 → iter f5 i 0 = iter f5 j 0 → i = j := by decide
      exact key i hi j hj h, by decide⟩
  k3 := by decide
  tauk := by decide
  kcyc := by decide
  Lk := by decide
  pathActive := fun _ _ => by simp [dxL]
  cycActive := fun _ _ _ => by simp [dxL]

/-- the raw contract form also holds (via the proven equivalence) -/
theorem raw_instance : RawSC f5 dxL dyR 0 4 4 2 := raw_of_sc sc_instance

/-- the general theorem specialised to the instance: blind at N = 5 = k+1 on both panels -/
theorem instance_blind_N5 : BlindAt f5 dxL dyR 4 FullP 4 ∧ BlindAt f5 dxL dyR 4 SymP 4 :=
  (HSC_exact sc_instance 4).1 (by omega)

/-- ... and first difference exactly at t = k+1 = 5 for N = 6 -/
theorem instance_first_N6 : FirstAt f5 dxL dyR 4 FullP 5 5 ∧ FirstAt f5 dxL dyR 4 SymP 5 5 :=
  (HSC_exact sc_instance 5).2 (by omega)

/-! ## Boundary instance computed directly (independent of the proof): N = k+2 = 6 -/

/-- seed `a_2 a_0^5` = 2 0 0 0 0 0 -/
theorem boundary_seed : (List.ofFn (seed0 (n := 5) f5 0)) = [2, 0, 0, 0, 0, 0] := by decide

theorem boundary_first_difference :
    readout f5 dxL (seed0 (n := 5) f5 0) 4 5 ≠ readout f5 dyR (seed0 (n := 5) f5 0) 4 5 ∧
    (∀ t, t < 5 → readout f5 dxL (seed0 (n := 5) f5 0) 4 t = readout f5 dyR (seed0 (n := 5) f5 0) 4 t) := by
  decide

theorem boundary_values :
    readout f5 dxL (seed0 (n := 5) f5 0) 4 5 = 1 ∧ readout f5 dyR (seed0 (n := 5) f5 0) 4 5 = 0 := by
  decide

/-! ## Negative controls: wrong thresholds are refuted -/

/-- `N_min = k+1` is false for the instance -/
theorem wrong_nmin : ¬ IsNmin f5 dxL dyR 4 FullP 5 := by
  intro h
  have := nmin_unique f5 dxL dyR 4 FullP h (HSC_scale_minima sc_instance).1
  omega

/-- blindness at the threshold `N = k+2` is false (Full and Sym) -/
theorem wrong_blind_at_threshold :
    ¬ BlindAt f5 dxL dyR 4 FullP 5 ∧ ¬ BlindAt f5 dxL dyR 4 SymP 5 := by
  obtain ⟨hF, hS⟩ := (HSC_exact sc_instance 5).2 (by omega)
  exact ⟨fun hb => by obtain ⟨_, ⟨s, hs, hd⟩, _⟩ := hF; exact hb s hs 5 (by omega) hd,
         fun hb => by obtain ⟨_, ⟨s, hs, hd⟩, _⟩ := hS; exact hb s hs 5 (by omega) hd⟩

/-- the horizon `T = k` is false at `N = k+2` -/
theorem wrong_horizon : ¬ FirstAt f5 dxL dyR 4 FullP 5 4 := by
  intro h
  have := firstAt_unique f5 dxL dyR 4 FullP h ((HSC_exact sc_instance 5).2 (by omega)).1
  omega

/-! ## Semantic replays of recorded traces -/

/-- P2/01 L3 gap witness: f=(1,2,3,4,3), LLLLL vs RLLLL, seed 0044, N=4:
    first transition gives 0143 and 1043, both states are then fixed. -/
def s0044 : State (Fin 5) 3 := fun i => ([0, 0, 4, 4] : List (Fin 5)).getD i.val 0

theorem l3_witness :
    List.ofFn (run f5 dxL s0044 1) = [0, 1, 4, 3] ∧ List.ofFn (run f5 dyR s0044 1) = [1, 0, 4, 3] ∧
    List.ofFn (run f5 dxL s0044 2) = [0, 1, 4, 3] ∧ List.ofFn (run f5 dyR s0044 2) = [1, 0, 4, 3] := by
  decide

/-- CE-B2-2 (P0B/05 §2, R16 note): f=(1,2,1), d=(L,L,R) vs (R,L,R), seed 0002, N=4, c=2.
    Recorded trace [C0,C1,C2] per transition t=1..5: x: [2,0,0],[0,1,0],[0,0,1],[0,1,0],[0,0,1];
    y: [2,0,0],[0,1,0],[0,0,0],[0,0,0],[0,0,0]. -/
def f3 : Fin 3 → Fin 3 := fun j => ([1, 2, 1] : List (Fin 3)).getD j.val 0
def dce : Fin 3 → Dir := fun j => ([Dir.L, Dir.L, Dir.R] : List Dir).getD j.val .off
def dce' : Fin 3 → Dir := fun j => ([Dir.R, Dir.L, Dir.R] : List Dir).getD j.val .off
def s0002 : State (Fin 3) 3 := fun i => ([0, 0, 0, 2] : List (Fin 3)).getD i.val 0

def traceCE (d : Fin 3 → Dir) : List (List Nat) :=
  (List.range 5).map fun t => (List.range 3).map fun j =>
    readout f3 d s0002 (⟨j % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) (t + 1)

theorem ce_b2_2_trace :
    traceCE dce = [[2,0,0],[0,1,0],[0,0,1],[0,1,0],[0,0,1]] ∧
    traceCE dce' = [[2,0,0],[0,1,0],[0,0,0],[0,0,0],[0,0,0]] := by
  decide


/-! ## R16 §2 sentence (erratum candidate) and a side-branch SC instance

  R16/INDEPENDENT-PROOF-RECONSTRUCTION.md §2 states literally: "if b ∉ fwd(a) then
  f(b) ∉ fwd(a)". The instance below (letter 5 is a side branch into a_1) refutes that
  sentence, while the implication actually used, `f b ∉ fwd(a) → b ∉ fwd(a)`
  (forward closure `fwd_f`), holds in general. The same instance is an SC instance with a
  side inflow, so side branches are genuinely covered by the general theorems. -/

def f6 : Fin 6 → Fin 6 := fun j => ([1, 2, 3, 4, 3, 1] : List (Fin 6)).getD j.val 0
def dx6 : Fin 6 → Dir := fun _ => .L
def dy6 : Fin 6 → Dir := fun j => if j.val = 0 then .R else .L

theorem f6_orbit_lt : ∀ j, (iter f6 j 0).val < 5 := by
  intro j
  induction j with
  | zero => decide
  | succ j ih =>
    rw [iter_succ]
    have key : ∀ b : Fin 6, b.val < 5 → (f6 b).val < 5 := by decide
    exact key _ ih

theorem r16_sentence_refuted : ¬ InFwd f6 0 5 ∧ InFwd f6 0 (f6 5) := by
  refine ⟨fun ⟨j, hj⟩ => ?_, ⟨1, rfl⟩⟩
  have := f6_orbit_lt j
  rw [hj] at this
  exact absurd this (by decide)

/-- the correct direction, in general: `f b ∉ fwd(a) → b ∉ fwd(a)` -/
theorem fwd_contra {α : Type} [DecidableEq α] {f : α → α} {a b : α} (h : ¬ InFwd f a (f b)) : ¬ InFwd f a b :=
  fun hb => h (fwd_f hb)

theorem sc_side_instance : SC f6 dx6 dy6 0 4 3 2 where
  nofix := by decide
  hxa := rfl
  hya := rfl
  same := by decide
  orbit := ⟨by decide, by decide, fun i j hi hj h => by
      have key : ∀ i, i < 5 → ∀ j, j < 5 → iter f6 i 0 = iter f6 j 0 → i = j := by decide
      exact key i hi j hj h, by decide⟩
  k3 := by decide
  tauk := by decide
  kcyc := by decide
  Lk := by decide
  pathActive := fun _ _ => by simp [dx6]
  cycActive := fun _ _ _ => by simp [dx6]

theorem side_instance_blind_N5 : BlindAt f6 dx6 dy6 4 FullP 4 ∧ BlindAt f6 dx6 dy6 4 SymP 4 :=
  (HSC_exact sc_side_instance 4).1 (by omega)

end HSC
