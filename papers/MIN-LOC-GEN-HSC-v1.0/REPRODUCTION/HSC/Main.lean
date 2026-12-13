/-
  Module 6/6: the contract-level statements.
  Panels Full/Sym, readout differences with a common seed, horizons (Blind = T_c(N)=∞,
  FirstAt T = T_c(N)=T), scale thresholds N_min / N_eventual over positive scales N = n+1,
  and the four central theorems HSC_blind, HSC_causal, HSC_attain, HSC_exact (+ minima),
  stated for an arbitrary letter type (in particular every finite alphabet), both in the
  certificate form `SC` and in the raw contract form `RawSC`.
-/
import HSC.Attain

namespace HSC

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {α : Type} [DecidableEq α]

/-! ## Contract-level definitions -/

/-- a panel: a set of admissible (labelled) seeds at every ring size `N = n+1` -/
abbrev Panel (α : Type) := ∀ n : Nat, State α n → Prop

/-- Full: all labelled words -/
def FullP : Panel α := fun _ _ => True

/-- Sym: words equal to their reflection modulo rotation -/
def SymP : Panel α := fun _ s => Sym s

/-- the same seed `s` gives different readouts of `c` at transition `t` -/
def Differs (f : α → α) (dx dy : α → Dir) (c : α) {n : Nat} (s : State α n) (t : Nat) : Prop :=
  readout f dx s c t ≠ readout f dy s c t

section Defs

variable (f : α → α) (dx dy : α → Dir) (c : α) (P : Panel α)

/-- `T_c(N) = ∞` on panel `P` at `N = n+1` (non-empty panel, no differing transition) -/
def BlindAt (n : Nat) : Prop := ∀ s, P n s → ∀ t, 1 ≤ t → ¬ Differs f dx dy c s t

/-- `T_c(N) = T`: first positive transition with a differing seed of the panel -/
def FirstAt (n T : Nat) : Prop :=
  1 ≤ T ∧ (∃ s, P n s ∧ Differs f dx dy c s T) ∧
    ∀ s, P n s → ∀ t, 1 ≤ t → t < T → ¬ Differs f dx dy c s t

/-- some seed of the panel is distinguished at some positive transition -/
def Visible (n : Nat) : Prop := ∃ s, P n s ∧ ∃ t, 1 ≤ t ∧ Differs f dx dy c s t

/-- `N_min = M`: least visible positive scale -/
def IsNmin (M : Nat) : Prop :=
  1 ≤ M ∧ Visible f dx dy c P (M - 1) ∧ ∀ N, 1 ≤ N → N < M → ¬ Visible f dx dy c P (N - 1)

/-- `N_eventual = M`: least positive scale from which every scale is visible -/
def IsNeventual (M : Nat) : Prop :=
  1 ≤ M ∧ (∀ N, M ≤ N → Visible f dx dy c P (N - 1)) ∧
    ∀ M', 1 ≤ M' → M' < M → ¬ ∀ N, M' ≤ N → Visible f dx dy c P (N - 1)

/-! ### Well-definedness of the horizon and threshold notions -/

theorem firstAt_unique {n T T' : Nat} (h : FirstAt f dx dy c P n T) (h' : FirstAt f dx dy c P n T') :
    T = T' := by
  obtain ⟨h1, ⟨s, hs, hd⟩, hmin⟩ := h
  obtain ⟨h1', ⟨s', hs', hd'⟩, hmin'⟩ := h'
  refine Classical.byContradiction fun hne => ?_
  by_cases hlt : T < T'
  · exact hmin' s hs T h1 hlt hd
  · exact hmin s' hs' T' h1' (by omega) hd'

theorem blind_iff_not_visible (n : Nat) : BlindAt f dx dy c P n ↔ ¬ Visible f dx dy c P n := by
  constructor
  · intro hb ⟨s, hs, t, ht, hd⟩; exact hb s hs t ht hd
  · intro hv s hs t ht hd; exact hv ⟨s, hs, t, ht, hd⟩

/-- the horizon is the minimum: visible ⇔ some (unique) first time exists -/
theorem visible_iff_firstAt (n : Nat) : Visible f dx dy c P n ↔ ∃ T, FirstAt f dx dy c P n T := by
  constructor
  · intro ⟨s, hs, t, ht, hd⟩
    obtain ⟨T, ⟨hT, s0, hs0, hd0⟩, hmin⟩ :=
      exists_least (fun T => 1 ≤ T ∧ ∃ s, P n s ∧ Differs f dx dy c s T) t ⟨ht, s, hs, hd⟩
    exact ⟨T, hT, ⟨s0, hs0, hd0⟩, fun s1 hs1 t1 ht1 hlt hd1 => hmin t1 hlt ⟨ht1, s1, hs1, hd1⟩⟩
  · intro ⟨T, hT, ⟨s, hs, hd⟩, _⟩; exact ⟨s, hs, T, hT, hd⟩

theorem nmin_unique {M M' : Nat} (h : IsNmin f dx dy c P M) (h' : IsNmin f dx dy c P M') : M = M' := by
  obtain ⟨h1, hv, hmin⟩ := h
  obtain ⟨h1', hv', hmin'⟩ := h'
  refine Classical.byContradiction fun hne => ?_
  by_cases hlt : M < M'
  · exact hmin' M h1 hlt hv
  · exact hmin M' h1' (by omega) hv'

theorem neventual_unique {M M' : Nat} (h : IsNeventual f dx dy c P M)
    (h' : IsNeventual f dx dy c P M') : M = M' := by
  obtain ⟨h1, hv, hmin⟩ := h
  obtain ⟨h1', hv', hmin'⟩ := h'
  refine Classical.byContradiction fun hne => ?_
  by_cases hlt : M < M'
  · exact hmin' M h1 hlt hv
  · exact hmin M' h1' (by omega) hv'

end Defs

/-- constant words are symmetric: both panels are non-empty at every scale -/
theorem sym_const {n : Nat} (b : α) : Sym (fun (_ : Pos n) => b) := ⟨⟨0, by omega⟩, fun _ => rfl⟩

theorem panels_nonempty (n : Nat) (b : α) :
    (∃ s : State α n, SymP n s) ∧ (∃ s : State α n, FullP n s) :=
  ⟨⟨fun _ => b, sym_const b⟩, ⟨fun _ => b, trivial⟩⟩

theorem sym_sub_full {n : Nat} (s : State α n) : SymP n s → FullP n s := fun _ => trivial

/-! ## Central theorems (certificate form) -/

section Central

variable {f : α → α} {dx dy : α → Dir} {a : α} {k τ L : Nat}

/-- all-time blindness, counter form, from the dynamics -/
theorem hsc_blind_cnt (S : SC f dx dy a k τ L) {n : Nat} (hn : n + 1 < k + 2) (s : State α n)
    (t : Nat) : Cnt dx (run f dx s t) (iter f k a) = Cnt dy (run f dy s t) (iter f k a) := by
  by_cases hc : Const s
  · exact homogeneous_blind f S.contrast hc _ t
  · have hm := not_const_mixed hc
    refine Classical.byContradiction fun hne => ?_
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := main_bound S.orbit S.tauk S.kcyc S.contrast.symm hm t h; omega
    · have := main_bound S.orbit S.tauk S.kcyc S.contrast hm t h; omega

/-- **HSC_blind**: for every SC instance, every `N = n+1 < k+2`, every (Full) seed and every
    positive transition `t`, the two readouts of `c = a_k` coincide. -/
theorem HSC_blind (S : SC f dx dy a k τ L) {n : Nat} (hn : n + 1 < k + 2) (s : State α n)
    (t : Nat) (ht : 1 ≤ t) : readout f dx s (iter f k a) t = readout f dy s (iter f k a) t :=
  hsc_blind_cnt S hn s (t - 1)

/-- **HSC_causal**: at every scale and for every common seed, transitions `1 ≤ t < k+1`
    give equal readouts. -/
theorem HSC_causal (S : SC f dx dy a k τ L) {n : Nat} (s : State α n) (t : Nat) (ht : 1 ≤ t)
    (htk : t < k + 1) : readout f dx s (iter f k a) t = readout f dy s (iter f k a) t :=
  causal_cnt S.orbit S.kcyc S.contrast s (t - 1) (by omega)

/-- **HSC_attain**: for every `N = n+1 ≥ k+2` the explicit seed `a_2 a_0^{N-1}` is in Sym and
    the readouts differ at transition `k+1`, by exactly one. -/
theorem HSC_attain (S : SC f dx dy a k τ L) {n : Nat} (hN : k + 2 ≤ n + 1) :
    Sym (seed0 (n := n) f a) ∧
    Differs f dx dy (iter f k a) (seed0 (n := n) f a) (k + 1) ∧
    (readout f dx (seed0 (n := n) f a) (iter f k a) (k + 1) =
        readout f dy (seed0 (n := n) f a) (iter f k a) (k + 1) + 1 ∨
     readout f dy (seed0 (n := n) f a) (iter f k a) (k + 1) =
        readout f dx (seed0 (n := n) f a) (iter f k a) (k + 1) + 1) := by
  have hc := attain_counts S hN
  have hk3 := S.k3
  refine ⟨seed0_sym f a, ?_, ?_⟩
  · unfold Differs; rw [readout_succ, readout_succ]
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
  · rw [readout_succ, readout_succ]
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega

/-- **HSC_exact**: on Full and on Sym, `T_c(N) = ∞` for `1 ≤ N < k+2` and `T_c(N) = k+1` for
    `N ≥ k+2` (scale `N = n+1`). -/
theorem HSC_exact (S : SC f dx dy a k τ L) (n : Nat) :
    (n + 1 < k + 2 →
      BlindAt f dx dy (iter f k a) FullP n ∧ BlindAt f dx dy (iter f k a) SymP n) ∧
    (k + 2 ≤ n + 1 →
      FirstAt f dx dy (iter f k a) FullP n (k + 1) ∧ FirstAt f dx dy (iter f k a) SymP n (k + 1)) := by
  constructor
  · intro hn
    exact ⟨fun s _ t ht hd => hd (HSC_blind S hn s t ht),
           fun s _ t ht hd => hd (HSC_blind S hn s t ht)⟩
  · intro hN
    obtain ⟨hsym, hdiff, _⟩ := HSC_attain S hN
    exact ⟨⟨by omega, ⟨seed0 f a, trivial, hdiff⟩, fun s _ t ht htk hd => hd (HSC_causal S s t ht htk)⟩,
           ⟨by omega, ⟨seed0 f a, hsym, hdiff⟩, fun s _ t ht htk hd => hd (HSC_causal S s t ht htk)⟩⟩

theorem visible_iff (S : SC f dx dy a k τ L) (P : Panel α) (hP : P = FullP ∨ P = SymP) (n : Nat) :
    Visible f dx dy (iter f k a) P n ↔ k + 2 ≤ n + 1 := by
  constructor
  · intro ⟨s, hs, t, ht, hd⟩
    refine Classical.byContradiction fun h => hd (HSC_blind S (by omega) s t ht)
  · intro hN
    obtain ⟨hsym, hdiff, _⟩ := HSC_attain S hN
    rcases hP with hP | hP <;> subst hP
    · exact ⟨seed0 f a, trivial, k + 1, by omega, hdiff⟩
    · exact ⟨seed0 f a, hsym, k + 1, by omega, hdiff⟩

/-- **Scale minima**: `N_min = N_eventual = k+2` on Full and on Sym, derived from the
    definitions over positive scales. -/
theorem HSC_scale_minima (S : SC f dx dy a k τ L) :
    IsNmin f dx dy (iter f k a) FullP (k + 2) ∧ IsNeventual f dx dy (iter f k a) FullP (k + 2) ∧
    IsNmin f dx dy (iter f k a) SymP (k + 2) ∧ IsNeventual f dx dy (iter f k a) SymP (k + 2) := by
  have hk3 := S.k3
  have nm : ∀ P : Panel α, (P = FullP ∨ P = SymP) →
      IsNmin f dx dy (iter f k a) P (k + 2) ∧ IsNeventual f dx dy (iter f k a) P (k + 2) := by
    intro P hP
    have V := visible_iff S P hP
    refine ⟨⟨by omega, (V _).mpr (by omega), fun N h1 h2 hv => ?_⟩,
            ⟨by omega, fun N hN => (V _).mpr (by omega), fun M' h1 h2 hall => ?_⟩⟩
    · have := (V _).mp hv; omega
    · have := (V _).mp (hall (k + 1) (by omega)); omega
  obtain ⟨a1, a2⟩ := nm FullP (Or.inl rfl)
  obtain ⟨b1, b2⟩ := nm SymP (Or.inr rfl)
  exact ⟨a1, a2, b1, b2⟩

/-- the exact classification in one statement -/
theorem HSC_main (S : SC f dx dy a k τ L) :
    (∀ n, n + 1 < k + 2 →
      BlindAt f dx dy (iter f k a) FullP n ∧ BlindAt f dx dy (iter f k a) SymP n) ∧
    (∀ n, k + 2 ≤ n + 1 →
      FirstAt f dx dy (iter f k a) FullP n (k + 1) ∧ FirstAt f dx dy (iter f k a) SymP n (k + 1)) ∧
    IsNmin f dx dy (iter f k a) FullP (k + 2) ∧ IsNeventual f dx dy (iter f k a) FullP (k + 2) ∧
    IsNmin f dx dy (iter f k a) SymP (k + 2) ∧ IsNeventual f dx dy (iter f k a) SymP (k + 2) :=
  ⟨fun n => (HSC_exact S n).1, fun n => (HSC_exact S n).2, HSC_scale_minima S⟩

end Central

/-! ## Raw contract form (no tail parameter; `c`, `k = dist(a,c)`, `L_c`) -/

theorem HSC_main_raw {f : α → α} {dx dy : α → Dir} {a c : α} {k Lc : Nat}
    (R : RawSC f dx dy a c k Lc) :
    (∀ n, n + 1 < k + 2 → BlindAt f dx dy c FullP n ∧ BlindAt f dx dy c SymP n) ∧
    (∀ n, k + 2 ≤ n + 1 → FirstAt f dx dy c FullP n (k + 1) ∧ FirstAt f dx dy c SymP n (k + 1)) ∧
    IsNmin f dx dy c FullP (k + 2) ∧ IsNeventual f dx dy c FullP (k + 2) ∧
    IsNmin f dx dy c SymP (k + 2) ∧ IsNeventual f dx dy c SymP (k + 2) := by
  obtain ⟨τ, S, hc⟩ := sc_of_raw R
  subst hc
  exact HSC_main S

/-- explicit finite-alphabet form: letters `Fin q`, `q ≥ 3` (the hypothesis `3 ≤ q` is part of
    the contract; the proof does not need finiteness). -/
theorem HSC_main_fin (q : Nat) (hq : 3 ≤ q) {f : Fin q → Fin q} {dx dy : Fin q → Dir}
    {a c : Fin q} {k Lc : Nat} (R : RawSC f dx dy a c k Lc) :
    (∀ n, n + 1 < k + 2 → BlindAt f dx dy c FullP n ∧ BlindAt f dx dy c SymP n) ∧
    (∀ n, k + 2 ≤ n + 1 → FirstAt f dx dy c FullP n (k + 1) ∧ FirstAt f dx dy c SymP n (k + 1)) ∧
    IsNmin f dx dy c FullP (k + 2) ∧ IsNeventual f dx dy c FullP (k + 2) ∧
    IsNmin f dx dy c SymP (k + 2) ∧ IsNeventual f dx dy c SymP (k + 2) :=
  HSC_main_raw R

end HSC
