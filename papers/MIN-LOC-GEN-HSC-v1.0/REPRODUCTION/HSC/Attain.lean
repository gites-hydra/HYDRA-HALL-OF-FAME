/-
  Module 5/6: attainment. The explicit seed `a_2 a_0^{N-1}` (position 0 carries `a_2`) is
  reflection-symmetric and, for every `N ≥ k+2`, the readouts of `c = a_k` differ (by exactly
  one) at transition `k+1`. Block propagation is proved through an arc invariant.
-/
import HSC.Blind

namespace HSC

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {α : Type} [DecidableEq α]

theorem run_add {n : Nat} (f : α → α) (d : α → Dir) (s : State α n) (p q : Nat) :
    run f d s (p + q) = run f d (run f d s q) p := by
  induction p with
  | zero => simp [run]
  | succ p ih => rw [Nat.succ_add, run_succ, run_succ, ih]

/-! ## Arc invariant -/

/-- At step `j` the letter `a_j` occupies exactly the cyclic arc `{off lo w < m}`; outside
    positions are quiet, carry no later path letter, and the two cells bordering the arc do
    not carry `a_j`. -/
structure Inv {n : Nat} (f : α → α) (d : α → Dir) (a : α) (k j : Nat) (s : State α n)
    (lo : Pos n) (m : Nat) : Prop where
  m1 : 1 ≤ m
  mn : m ≤ n
  arc : ∀ w, off lo w < m → s w = iter f j a
  quiet : ∀ w, m ≤ off lo w → firesB d s w = false
  far : ∀ w, m ≤ off lo w → ∀ l, j < l → l ≤ k → s w ≠ iter f l a
  edge : ∀ w, (off lo w = m ∨ off lo w = n) → s w ≠ iter f j a

section InvLemmas

variable {n : Nat} {f : α → α} {d : α → Dir} {a : α} {k j : Nat} {s : State α n} {lo : Pos n}
  {m : Nat}

theorem Inv.fires_letter (I : Inv f d a k j s lo m) {w : Pos n} (h : firesB d s w = true) :
    off lo w < m ∧ s w = iter f j a := by
  by_cases hw : off lo w < m
  · exact ⟨hw, I.arc w hw⟩
  · rw [I.quiet w (by omega)] at h; exact absurd h (by simp)

theorem Inv.step_val (I : Inv f d a k j s lo m) (w : Pos n) :
    step f d s w = s w ∨ step f d s w = iter f (j+1) a := by
  rcases step_cases f d s w with h | ⟨hf, h⟩
  · left; exact h
  · right; rw [h, (I.fires_letter hf).2]; rfl

/-- a quiet cell whose letter is not `a_{j+1}` stays quiet after the step -/
theorem Inv.quiet_step (I : Inv f d a k j s lo m) {w : Pos n} (hq : firesB d s w = false)
    (hne : s w ≠ iter f (j+1) a) : firesB d (step f d s) w = false := by
  have hsw : step f d s w = s w := step_nofire hq
  unfold firesB
  rw [hsw]
  cases hdir : d (s w) with
  | off => rfl
  | L =>
    have hold : s (prv w) ≠ s w := by
      intro e; unfold firesB at hq; rw [hdir] at hq; simp [e] at hq
    simp only [decide_eq_false_iff_not]
    rcases I.step_val (prv w) with h | h
    · rw [h]; exact hold
    · rw [h]; exact fun e => hne e.symm
  | R =>
    have hold : s (nxt w) ≠ s w := by
      intro e; unfold firesB at hq; rw [hdir] at hq; simp [e] at hq
    simp only [decide_eq_false_iff_not]
    rcases I.step_val (nxt w) with h | h
    · rw [h]; exact hold
    · rw [h]; exact fun e => hne e.symm

/-- generic step: given the firing set is the arc `{off lo' w < m-1}`, the invariant passes
    to `j+1` with that arc, and the counter of `a_j` equals `m-1`. -/
theorem Inv.advance (I : Inv f d a k j s lo m) (hm2 : 2 ≤ m) (hjk : j < k)
    (hdist : ∀ i i', i ≤ k → i' ≤ k → iter f i a = iter f i' a → i = i') (lo' : Pos n)
    (hfc : ∀ w, firesB d s w = true ↔ off lo' w < m - 1) :
    Inv f d a k (j+1) (step f d s) lo' (m - 1) ∧ Cnt d s (iter f j a) = m - 1 := by
  have hj1 : iter f j a ≠ iter f (j+1) a := fun e => by
    have := hdist j (j+1) (by omega) (by omega) e; omega
  -- letters of non-firing cells differ from a_{j+1}
  have nf_ne : ∀ w, firesB d s w = false → s w ≠ iter f (j+1) a := by
    intro w hq
    by_cases hw : off lo w < m
    · rw [I.arc w hw]; exact hj1
    · exact I.far w (by omega) (j+1) (by omega) (by omega)
  have nf_of : ∀ w, m - 1 ≤ off lo' w → firesB d s w = false := by
    intro w hw
    cases h : firesB d s w
    · rfl
    · have := (hfc w).mp h; omega
  refine ⟨⟨by omega, by have := I.mn; omega, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro w hw
    have hf := (hfc w).mpr hw
    rw [step_fire hf, (I.fires_letter hf).2]; rfl
  · intro w hw
    exact I.quiet_step (nf_of w hw) (nf_ne w (nf_of w hw))
  · intro w hw l hl1 hl2
    rw [step_nofire (nf_of w hw)]
    by_cases ho : off lo w < m
    · rw [I.arc w ho]; intro e; have := hdist j l (by omega) hl2 e; omega
    · exact I.far w (by omega) l (by omega) hl2
  · intro w hw
    have hw' : m - 1 ≤ off lo' w := by
      rcases hw with h | h
      · omega
      · rw [h]; have := I.mn; omega
    rw [step_nofire (nf_of w hw')]
    exact nf_ne w (nf_of w hw')
  · rw [Cnt_eq, ← cnt_arc lo' (m - 1) (by have := I.mn; omega)]
    apply cnt_congr
    intro w
    constructor
    · intro ⟨_, hf⟩; exact (hfc w).mp hf
    · intro hw
      have hf := (hfc w).mpr hw
      exact ⟨(I.fires_letter hf).2, hf⟩

theorem Inv.fc_L (I : Inv f d a k j s lo m) (hd : d (iter f j a) = .L) (w : Pos n) :
    firesB d s w = true ↔ off (nxt lo) w < m - 1 := by
  have hmn := I.mn
  rw [off_nxt_lo]
  by_cases hw : off lo w < m
  · have hsw := I.arc w hw
    unfold firesB; rw [hsw, hd]
    simp only [decide_eq_true_eq]
    have hp := off_prv lo w
    by_cases h0 : off lo w = 0
    · rw [h0] at hp; simp only [ite_true] at hp
      simp only [h0, ite_true]
      constructor
      · intro e; exact absurd e (I.edge (prv w) (Or.inr hp))
      · intro h; omega
    · rw [if_neg h0] at hp
      simp only [h0, ite_false]
      constructor
      · intro _; omega
      · intro _; exact I.arc (prv w) (by omega)
  · rw [I.quiet w (by omega)]
    simp only [Bool.false_eq_true, false_iff]
    split <;> omega

theorem Inv.fc_R (I : Inv f d a k j s lo m) (hd : d (iter f j a) = .R) (w : Pos n) :
    firesB d s w = true ↔ off lo w < m - 1 := by
  have hmn := I.mn
  by_cases hw : off lo w < m
  · have hsw := I.arc w hw
    unfold firesB; rw [hsw, hd]
    simp only [decide_eq_true_eq]
    have hn := off_nxt lo w
    rw [if_neg (by omega)] at hn
    by_cases h1 : off lo w + 1 < m
    · constructor
      · intro _; omega
      · intro _; exact I.arc (nxt w) (by omega)
    · constructor
      · intro e; exact absurd e (I.edge (nxt w) (Or.inl (by omega)))
      · intro h; omega
  · rw [I.quiet w (by omega)]
    simp only [Bool.false_eq_true, false_iff]
    omega

theorem Inv.advance' (I : Inv f d a k j s lo m) (hm2 : 2 ≤ m) (hjk : j < k)
    (hdist : ∀ i i', i ≤ k → i' ≤ k → iter f i a = iter f i' a → i = i')
    (hact : d (iter f j a) ≠ .off) :
    (∃ lo', Inv f d a k (j+1) (step f d s) lo' (m - 1)) ∧ Cnt d s (iter f j a) = m - 1 := by
  cases hd : d (iter f j a) with
  | off => exact absurd hd hact
  | L =>
    obtain ⟨h1, h2⟩ := I.advance hm2 hjk hdist (nxt lo) (I.fc_L hd)
    exact ⟨⟨_, h1⟩, h2⟩
  | R =>
    obtain ⟨h1, h2⟩ := I.advance hm2 hjk hdist lo (I.fc_R hd)
    exact ⟨⟨_, h1⟩, h2⟩

theorem Inv.cnt (I : Inv f d a k j s lo m) (hact : d (iter f j a) ≠ .off) :
    Cnt d s (iter f j a) = m - 1 := by
  cases hd : d (iter f j a) with
  | off => exact absurd hd hact
  | L =>
    rw [Cnt_eq, ← cnt_arc (nxt lo) (m - 1) (by have := I.mn; omega)]
    apply cnt_congr; intro w
    constructor
    · intro ⟨_, hf⟩; exact (I.fc_L hd w).mp hf
    · intro hw; have hf := (I.fc_L hd w).mpr hw; exact ⟨(I.fires_letter hf).2, hf⟩
  | R =>
    rw [Cnt_eq, ← cnt_arc lo (m - 1) (by have := I.mn; omega)]
    apply cnt_congr; intro w
    constructor
    · intro ⟨_, hf⟩; exact (I.fc_R hd w).mp hf
    · intro hw; have hf := (I.fc_R hd w).mpr hw; exact ⟨(I.fires_letter hf).2, hf⟩

end InvLemmas

/-- propagation of the invariant from step `j0` to `j0 + r` (`≤ k`) -/
theorem inv_iter {n : Nat} {f : α → α} {d : α → Dir} {a : α} {k : Nat}
    (hdist : ∀ i i', i ≤ k → i' ≤ k → iter f i a = iter f i' a → i = i')
    (hact : ∀ j, j ≤ k → d (iter f j a) ≠ .off)
    {j0 : Nat} {s0 : State α n} {lo0 : Pos n} {m0 : Nat} (I0 : Inv f d a k j0 s0 lo0 m0) :
    ∀ r, j0 + r ≤ k → r + 1 ≤ m0 → ∃ lo, Inv f d a k (j0 + r) (run f d s0 r) lo (m0 - r) := by
  intro r
  induction r with
  | zero => intro _ _; refine ⟨lo0, ?_⟩; simp only [Nat.add_zero, Nat.sub_zero]; exact I0
  | succ r ih =>
    intro h1 h2
    obtain ⟨lo, I⟩ := ih (by omega) (by omega)
    obtain ⟨⟨lo', I'⟩, _⟩ := I.advance' (by omega) (by omega) hdist (hact _ (by omega))
    refine ⟨lo', ?_⟩
    rw [show j0 + (r+1) = (j0 + r) + 1 by omega, show m0 - (r+1) = m0 - r - 1 by omega, run_succ]
    exact I'

/-! ## Explicit seed and the first two transitions -/

/-- the attaining seed `a_2 a_0^{N-1}` -/
def seed0 {n : Nat} (f : α → α) (a : α) : State α n :=
  fun w => if w.val = 0 then iter f 2 a else iter f 0 a

/-- reflection about `b`: `i ↦ b - i (mod N)` -/
def refl {n : Nat} (b i : Pos n) : Pos n :=
  ⟨if i.val ≤ b.val then b.val - i.val else b.val + (n+1) - i.val, by
    have := b.isLt; have := i.isLt; split <;> omega⟩

/-- Sym panel: words equal to their reflection modulo rotation, `s(i) = s(b-i)` -/
def Sym {n : Nat} (s : State α n) : Prop := ∃ b : Pos n, ∀ i, s i = s (refl b i)

theorem refl_val {n : Nat} (b i : Pos n) :
    (refl b i).val = if i.val ≤ b.val then b.val - i.val else b.val + (n+1) - i.val := rfl

theorem seed0_sym {n : Nat} (f : α → α) (a : α) : Sym (seed0 (n := n) f a) := by
  refine ⟨⟨0, by omega⟩, fun i => ?_⟩
  have := i.isLt
  have hv := refl_val (⟨0, by omega⟩ : Pos n) i
  simp only at hv
  show seed0 f a i = seed0 f a (refl _ i)
  unfold seed0
  by_cases h : i.val = 0
  · rw [if_pos h, if_pos (by rw [hv]; split <;> omega)]
  · rw [if_neg h, if_neg (by rw [hv]; split <;> omega)]

section Base

variable {f : α → α} {dx dy : α → Dir} {a : α} {k τ L : Nat}

theorem step_quiet_eq {n : Nat} (f : α → α) (d : α → Dir) (s : State α n) (w : Pos n)
    (h1 : s (prv w) ≠ s w) (h2 : s (nxt w) ≠ s w) : step f d s w = s w :=
  step_nofire (firesB_false_of d s w h1 h2)

theorem step_dirL {n : Nat} (f : α → α) (d : α → Dir) (s : State α n) (w : Pos n)
    (h : d (s w) = .L) : step f d s w = if s (prv w) = s w then f (s w) else s w := by
  unfold step firesB; rw [h]; by_cases e : s (prv w) = s w <;> simp [e]

theorem step_dirR {n : Nat} (f : α → α) (d : α → Dir) (s : State α n) (w : Pos n)
    (h : d (s w) = .R) : step f d s w = if s (nxt w) = s w then f (s w) else s w := by
  unfold step firesB; rw [h]; by_cases e : s (nxt w) = s w <;> simp [e]

theorem SC.dist (S : SC f dx dy a k τ L) :
    ∀ i i', i ≤ k → i' ≤ k → iter f i a = iter f i' a → i = i' :=
  fun i i' h1 h2 e => S.orbit.distinct i i' (by have := S.kcyc; omega) (by have := S.kcyc; omega) e

end Base

/-! ## Explicit states as functions of the position value -/

def ofNat {n : Nat} (G : Nat → α) : State α n := fun w => G w.val

theorem ofNat_val {n : Nat} (G : Nat → α) (w : Pos n) (v : Nat) (h : w.val = v) :
    ofNat G w = G v := by simp [ofNat, h]

theorem prv_val_eq {n : Nat} (w : Pos n) (v : Nat) (h : (if w.val = 0 then n else w.val - 1) = v) :
    (prv w).val = v := by rw [prv_val]; exact h

theorem nxt_val_eq {n : Nat} (w : Pos n) (v : Nat) (h : (if w.val = n then 0 else w.val + 1) = v) :
    (nxt w).val = v := by rw [nxt_val]; exact h

section Explicit

variable {n : Nat} (b0 b1 b2 : α)

def G0 : Nat → α := fun v => if v = 0 then b2 else b0
def G1x : Nat → α := fun v => if v = 0 then b2 else if v = 1 then b0 else b1
def G1y (n : Nat) : Nat → α := fun v => if v = 0 then b2 else if v = n then b0 else b1
def G2xL : Nat → α := fun v => if v = 0 then b2 else if v = 1 then b0 else if v = 2 then b1 else b2
def G2xR (n : Nat) : Nat → α := fun v => if v = 0 then b2 else if v = 1 then b0 else if v = n then b1 else b2
def G2yL (n : Nat) : Nat → α := fun v => if v = 0 then b2 else if v = 1 then b1 else if v = n then b0 else b2
def G2yR (n : Nat) : Nat → α := fun v => if v = n then b0 else if v = n - 1 then b1 else b2

end Explicit

section ExplicitSteps

variable {n : Nat} {f : α → α} {d : α → Dir} {b0 b1 b2 : α}
  (h01 : b0 ≠ b1) (h02 : b0 ≠ b2) (h12 : b1 ≠ b2) (hf0 : f b0 = b1) (hf1 : f b1 = b2)
  (hn : 4 ≤ n)

include h01 h02 h12 hf0 hf1 hn


theorem stepx1 (hd0 : d b0 = .L) :
    step f d (ofNat (n := n) (G0 b0 b2)) = ofNat (G1x b0 b1 b2) := by
  funext w
  have hw := w.isLt
  rw [ofNat_val (G1x b0 b1 b2) w w.val rfl]
  by_cases v0 : w.val = 0
  · have pv := prv_val_eq w n (by simp [v0])
    have nv := nxt_val_eq w 1 (by simp [v0]; omega)
    have e := ofNat_val (G0 b0 b2) w 0 v0
    have ep := ofNat_val (G0 b0 b2) (prv w) n pv
    have en := ofNat_val (G0 b0 b2) (nxt w) 1 nv
    simp only [G0, show n ≠ 0 by omega, show (1:Nat) ≠ 0 by omega, ite_true, ite_false] at e ep en
    rw [step_quiet_eq f d _ w (by rw [ep, e]; exact h02) (by rw [en, e]; exact h02), e]
    simp [G1x, v0]
  · have e := ofNat_val (G0 b0 b2) w w.val rfl
    simp only [G0, v0, ite_false] at e
    rw [step_dirL f d _ w (by rw [e]; exact hd0), e]
    by_cases v1 : w.val = 1
    · have ep := ofNat_val (G0 b0 b2) (prv w) 0 (prv_val_eq w 0 (by simp [v0, v1]))
      simp only [G0, ite_true] at ep
      rw [ep]; simp [G1x, v1, Ne.symm h02]
    · have ep := ofNat_val (G0 b0 b2) (prv w) (w.val - 1) (prv_val_eq w _ (by simp [v0]))
      simp only [G0, show w.val - 1 ≠ 0 by omega, ite_false] at ep
      rw [ep]; simp [G1x, v0, v1, hf0]

theorem stepy1 (hd0 : d b0 = .R) :
    step f d (ofNat (n := n) (G0 b0 b2)) = ofNat (G1y b0 b1 b2 n) := by
  funext w
  have hw := w.isLt
  rw [ofNat_val (G1y b0 b1 b2 n) w w.val rfl]
  by_cases v0 : w.val = 0
  · have pv := prv_val_eq w n (by simp [v0])
    have nv := nxt_val_eq w 1 (by simp [v0]; omega)
    have e := ofNat_val (G0 b0 b2) w 0 v0
    have ep := ofNat_val (G0 b0 b2) (prv w) n pv
    have en := ofNat_val (G0 b0 b2) (nxt w) 1 nv
    simp only [G0, show n ≠ 0 by omega, show (1:Nat) ≠ 0 by omega, ite_true, ite_false] at e ep en
    rw [step_quiet_eq f d _ w (by rw [ep, e]; exact h02) (by rw [en, e]; exact h02), e]
    simp [G1y, v0]
  · have e := ofNat_val (G0 b0 b2) w w.val rfl
    simp only [G0, v0, ite_false] at e
    rw [step_dirR f d _ w (by rw [e]; exact hd0), e]
    by_cases vn : w.val = n
    · have en := ofNat_val (G0 b0 b2) (nxt w) 0 (nxt_val_eq w 0 (by simp [vn]))
      simp only [G0, ite_true] at en
      rw [en]; simp [G1y, vn, v0, Ne.symm h02, show n ≠ 0 by omega]
    · have en := ofNat_val (G0 b0 b2) (nxt w) (w.val + 1) (nxt_val_eq w _ (by simp [vn]))
      simp only [G0, show w.val + 1 ≠ 0 by omega, ite_false] at en
      rw [en]; simp [G1y, v0, vn, hf0]

theorem stepx2L (hd1 : d b1 = .L) :
    step f d (ofNat (n := n) (G1x b0 b1 b2)) = ofNat (G2xL b0 b1 b2) := by
  funext w
  have hw := w.isLt
  rw [ofNat_val (G2xL b0 b1 b2) w w.val rfl]
  by_cases v0 : w.val = 0
  · have e := ofNat_val (G1x b0 b1 b2) w 0 v0
    have ep := ofNat_val (G1x b0 b1 b2) (prv w) n (prv_val_eq w n (by simp [v0]))
    have en := ofNat_val (G1x b0 b1 b2) (nxt w) 1 (nxt_val_eq w 1 (by simp [v0]; omega))
    simp only [G1x, show n ≠ 0 by omega, show n ≠ 1 by omega, show (1:Nat) ≠ 0 by omega,
      ite_true, ite_false] at e ep en
    rw [step_quiet_eq f d _ w (by rw [ep, e]; exact h12) (by rw [en, e]; exact h02), e]
    simp [G2xL, v0]
  · by_cases v1 : w.val = 1
    · have e := ofNat_val (G1x b0 b1 b2) w 1 v1
      have ep := ofNat_val (G1x b0 b1 b2) (prv w) 0 (prv_val_eq w 0 (by simp [v1]))
      have en := ofNat_val (G1x b0 b1 b2) (nxt w) 2 (nxt_val_eq w 2 (by simp [v1]; omega))
      simp only [G1x, show (2:Nat) ≠ 0 by omega, show (2:Nat) ≠ 1 by omega,
        show (1:Nat) ≠ 0 by omega, ite_true, ite_false] at e ep en
      rw [step_quiet_eq f d _ w (by rw [ep, e]; exact Ne.symm h02) (by rw [en, e]; exact Ne.symm h01), e]
      simp [G2xL, v1]
    · have e := ofNat_val (G1x b0 b1 b2) w w.val rfl
      simp only [G1x, v0, v1, ite_false] at e
      rw [step_dirL f d _ w (by rw [e]; exact hd1), e]
      by_cases v2 : w.val = 2
      · have ep := ofNat_val (G1x b0 b1 b2) (prv w) 1 (prv_val_eq w 1 (by simp [v2]))
        simp only [G1x, show (1:Nat) ≠ 0 by omega, ite_true, ite_false] at ep
        rw [ep]; simp [G2xL, v2, h01]
      · have ep := ofNat_val (G1x b0 b1 b2) (prv w) (w.val - 1) (prv_val_eq w _ (by simp [v0]))
        simp only [G1x, show w.val - 1 ≠ 0 by omega, show w.val - 1 ≠ 1 by omega, ite_false] at ep
        rw [ep]; simp [G2xL, v0, v1, v2, hf1]

theorem stepx2R (hd1 : d b1 = .R) :
    step f d (ofNat (n := n) (G1x b0 b1 b2)) = ofNat (G2xR b0 b1 b2 n) := by
  funext w
  have hw := w.isLt
  rw [ofNat_val (G2xR b0 b1 b2 n) w w.val rfl]
  by_cases v0 : w.val = 0
  · have e := ofNat_val (G1x b0 b1 b2) w 0 v0
    have ep := ofNat_val (G1x b0 b1 b2) (prv w) n (prv_val_eq w n (by simp [v0]))
    have en := ofNat_val (G1x b0 b1 b2) (nxt w) 1 (nxt_val_eq w 1 (by simp [v0]; omega))
    simp only [G1x, show n ≠ 0 by omega, show n ≠ 1 by omega, show (1:Nat) ≠ 0 by omega,
      ite_true, ite_false] at e ep en
    rw [step_quiet_eq f d _ w (by rw [ep, e]; exact h12) (by rw [en, e]; exact h02), e]
    simp [G2xR, v0]
  · by_cases v1 : w.val = 1
    · have e := ofNat_val (G1x b0 b1 b2) w 1 v1
      have ep := ofNat_val (G1x b0 b1 b2) (prv w) 0 (prv_val_eq w 0 (by simp [v1]))
      have en := ofNat_val (G1x b0 b1 b2) (nxt w) 2 (nxt_val_eq w 2 (by simp [v1]; omega))
      simp only [G1x, show (2:Nat) ≠ 0 by omega, show (2:Nat) ≠ 1 by omega,
        show (1:Nat) ≠ 0 by omega, ite_true, ite_false] at e ep en
      rw [step_quiet_eq f d _ w (by rw [ep, e]; exact Ne.symm h02) (by rw [en, e]; exact Ne.symm h01), e]
      simp [G2xR, v1, show (1:Nat) ≠ n by omega]
    · have e := ofNat_val (G1x b0 b1 b2) w w.val rfl
      simp only [G1x, v0, v1, ite_false] at e
      rw [step_dirR f d _ w (by rw [e]; exact hd1), e]
      by_cases vn : w.val = n
      · have en := ofNat_val (G1x b0 b1 b2) (nxt w) 0 (nxt_val_eq w 0 (by simp [vn]))
        simp only [G1x, ite_true] at en
        rw [en]; simp [G2xR, vn, show n ≠ 0 by omega, show n ≠ 1 by omega, Ne.symm h12]
      · have en := ofNat_val (G1x b0 b1 b2) (nxt w) (w.val + 1) (nxt_val_eq w _ (by simp [vn]))
        simp only [G1x, show w.val + 1 ≠ 0 by omega, show w.val + 1 ≠ 1 by omega, ite_false] at en
        rw [en]; simp [G2xR, v0, v1, vn, hf1]

theorem stepy2L (hd1 : d b1 = .L) :
    step f d (ofNat (n := n) (G1y b0 b1 b2 n)) = ofNat (G2yL b0 b1 b2 n) := by
  funext w
  have hw := w.isLt
  rw [ofNat_val (G2yL b0 b1 b2 n) w w.val rfl]
  by_cases v0 : w.val = 0
  · have e := ofNat_val (G1y b0 b1 b2 n) w 0 v0
    have ep := ofNat_val (G1y b0 b1 b2 n) (prv w) n (prv_val_eq w n (by simp [v0]))
    have en := ofNat_val (G1y b0 b1 b2 n) (nxt w) 1 (nxt_val_eq w 1 (by simp [v0]; omega))
    simp only [G1y, show n ≠ 0 by omega, show (1:Nat) ≠ n by omega, show (1:Nat) ≠ 0 by omega,
      ite_true, ite_false] at e ep en
    rw [step_quiet_eq f d _ w (by rw [ep, e]; exact h02) (by rw [en, e]; exact h12), e]
    simp [G2yL, v0]
  · by_cases vn : w.val = n
    · have e := ofNat_val (G1y b0 b1 b2 n) w n vn
      have ep := ofNat_val (G1y b0 b1 b2 n) (prv w) (n - 1) (prv_val_eq w _ (by simp [vn]; omega))
      have en := ofNat_val (G1y b0 b1 b2 n) (nxt w) 0 (nxt_val_eq w 0 (by simp [vn]))
      simp only [G1y, show n ≠ 0 by omega, show n - 1 ≠ 0 by omega, show n - 1 ≠ n by omega,
        ite_true, ite_false] at e ep en
      rw [step_quiet_eq f d _ w (by rw [ep, e]; exact Ne.symm h01) (by rw [en, e]; exact Ne.symm h02), e]
      simp [G2yL, vn, show n ≠ 0 by omega, show n ≠ 1 by omega]
    · have e := ofNat_val (G1y b0 b1 b2 n) w w.val rfl
      simp only [G1y, v0, vn, ite_false] at e
      rw [step_dirL f d _ w (by rw [e]; exact hd1), e]
      by_cases v1 : w.val = 1
      · have ep := ofNat_val (G1y b0 b1 b2 n) (prv w) 0 (prv_val_eq w 0 (by simp [v1]))
        simp only [G1y, ite_true] at ep
        rw [ep]; simp [G2yL, v1, h12, Ne.symm h12]
      · have ep := ofNat_val (G1y b0 b1 b2 n) (prv w) (w.val - 1) (prv_val_eq w _ (by simp [v0]))
        simp only [G1y, show w.val - 1 ≠ 0 by omega, show w.val - 1 ≠ n by omega, ite_false] at ep
        rw [ep]; simp [G2yL, v0, v1, vn, hf1]

theorem stepy2R (hd1 : d b1 = .R) :
    step f d (ofNat (n := n) (G1y b0 b1 b2 n)) = ofNat (G2yR b0 b1 b2 n) := by
  funext w
  have hw := w.isLt
  rw [ofNat_val (G2yR b0 b1 b2 n) w w.val rfl]
  by_cases v0 : w.val = 0
  · have e := ofNat_val (G1y b0 b1 b2 n) w 0 v0
    have ep := ofNat_val (G1y b0 b1 b2 n) (prv w) n (prv_val_eq w n (by simp [v0]))
    have en := ofNat_val (G1y b0 b1 b2 n) (nxt w) 1 (nxt_val_eq w 1 (by simp [v0]; omega))
    simp only [G1y, show n ≠ 0 by omega, show (1:Nat) ≠ n by omega, show (1:Nat) ≠ 0 by omega,
      ite_true, ite_false] at e ep en
    rw [step_quiet_eq f d _ w (by rw [ep, e]; exact h02) (by rw [en, e]; exact h12), e]
    simp [G2yR, v0, show (0:Nat) ≠ n by omega, show (0:Nat) ≠ n - 1 by omega]
  · by_cases vn : w.val = n
    · have e := ofNat_val (G1y b0 b1 b2 n) w n vn
      have ep := ofNat_val (G1y b0 b1 b2 n) (prv w) (n - 1) (prv_val_eq w _ (by simp [vn]; omega))
      have en := ofNat_val (G1y b0 b1 b2 n) (nxt w) 0 (nxt_val_eq w 0 (by simp [vn]))
      simp only [G1y, show n ≠ 0 by omega, show n - 1 ≠ 0 by omega, show n - 1 ≠ n by omega,
        ite_true, ite_false] at e ep en
      rw [step_quiet_eq f d _ w (by rw [ep, e]; exact Ne.symm h01) (by rw [en, e]; exact Ne.symm h02), e]
      simp [G2yR, vn]
    · have e := ofNat_val (G1y b0 b1 b2 n) w w.val rfl
      simp only [G1y, v0, vn, ite_false] at e
      rw [step_dirR f d _ w (by rw [e]; exact hd1), e]
      by_cases vm : w.val = n - 1
      · have en := ofNat_val (G1y b0 b1 b2 n) (nxt w) n (nxt_val_eq w _ (by simp [vn]; omega))
        simp only [G1y, show n ≠ 0 by omega, ite_true, ite_false] at en
        rw [en]; simp [G2yR, vn, vm, h01, Ne.symm h01, show n - 1 ≠ n by omega]
      · have en := ofNat_val (G1y b0 b1 b2 n) (nxt w) (w.val + 1) (nxt_val_eq w _ (by simp [vn]))
        simp only [G1y, show w.val + 1 ≠ 0 by omega, show w.val + 1 ≠ n by omega, ite_false] at en
        rw [en]; simp [G2yR, vn, vm, hf1]

end ExplicitSteps


/-! ## Invariant at step 2 from explicit descriptions -/

def offv (n lo v : Nat) : Nat := if lo ≤ v then v - lo else v + (n+1) - lo
def prvv (n v : Nat) : Nat := if v = 0 then n else v - 1
def nxtv (n v : Nat) : Nat := if v = n then 0 else v + 1

theorem inv_of_explicit {n : Nat} {f : α → α} {d : α → Dir} {a : α} {k j : Nat} (G : Nat → α)
    (lo : Pos n) (m : Nat) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (harc : ∀ v, v < n + 1 → offv n lo.val v < m → G v = iter f j a)
    (hquiet : ∀ v, v < n + 1 → m ≤ offv n lo.val v → G (prvv n v) ≠ G v ∧ G (nxtv n v) ≠ G v)
    (hfar : ∀ v, v < n + 1 → m ≤ offv n lo.val v → ∀ l, j < l → l ≤ k → G v ≠ iter f l a)
    (hedge : ∀ v, v < n + 1 → (offv n lo.val v = m ∨ offv n lo.val v = n) → G v ≠ iter f j a) :
    Inv f d a k j (ofNat (n := n) G) lo m := by
  have hoff : ∀ w : Pos n, off lo w = offv n lo.val w.val := fun w => rfl
  refine ⟨hm1, hmn, ?_, ?_, ?_, ?_⟩
  · intro w hw; rw [hoff] at hw; exact harc w.val w.isLt hw
  · intro w hw
    rw [hoff] at hw
    obtain ⟨h1, h2⟩ := hquiet w.val w.isLt hw
    apply firesB_false_of
    · rw [ofNat_val G (prv w) _ (prv_val w)]; exact h1
    · rw [ofNat_val G (nxt w) _ (nxt_val w)]; exact h2
  · intro w hw; rw [hoff] at hw; exact hfar w.val w.isLt hw
  · intro w hw; rw [hoff] at hw; exact hedge w.val w.isLt hw

macro "exfin" : tactic =>
  `(tactic| first | rfl | (exfalso; omega) | assumption | (exact Ne.symm (by assumption)))

section Step2

variable {n : Nat} {f : α → α} {d : α → Dir} {a : α} {k : Nat} {b0 b1 : α}
  (h01 : b0 ≠ b1) (h02 : b0 ≠ iter f 2 a) (h12 : b1 ≠ iter f 2 a) (hn : 4 ≤ n)
  (hfar0 : ∀ l, 2 < l → l ≤ k → b0 ≠ iter f l a) (hfar1 : ∀ l, 2 < l → l ≤ k → b1 ≠ iter f l a)
  (hfar2 : ∀ l, 2 < l → l ≤ k → iter f 2 a ≠ iter f l a)

include h01 h02 h12 hn hfar0 hfar1 hfar2

theorem inv_x2L : Inv f d a k 2 (ofNat (n := n) (G2xL b0 b1 (iter f 2 a))) ⟨3, by omega⟩ (n - 1) := by
  apply inv_of_explicit _ _ _ (by omega) (by omega)
  · intro v hv h; simp only [offv] at h; simp only [G2xL]
    split at h <;> (repeat' split) <;> exfin
  · intro v hv h; simp only [offv] at h; simp only [G2xL, prvv, nxtv]
    constructor <;> (split at h <;> (repeat' split) <;> exfin)
  · intro v hv h l hl1 hl2
    have := hfar0 l hl1 hl2; have := hfar1 l hl1 hl2; have := hfar2 l hl1 hl2
    simp only [offv] at h; simp only [G2xL]
    split at h <;> (repeat' split) <;> exfin
  · intro v hv h; simp only [offv] at h; simp only [G2xL]
    rcases h with h | h <;> (split at h <;> (repeat' split) <;> exfin)

theorem inv_x2R : Inv f d a k 2 (ofNat (n := n) (G2xR b0 b1 (iter f 2 a) n)) ⟨2, by omega⟩ (n - 2) := by
  apply inv_of_explicit _ _ _ (by omega) (by omega)
  · intro v hv h; simp only [offv] at h; simp only [G2xR]
    split at h <;> (repeat' split) <;> exfin
  · intro v hv h; simp only [offv] at h; simp only [G2xR, prvv, nxtv]
    constructor <;> (split at h <;> (repeat' split) <;> exfin)
  · intro v hv h l hl1 hl2
    have := hfar0 l hl1 hl2; have := hfar1 l hl1 hl2; have := hfar2 l hl1 hl2
    simp only [offv] at h; simp only [G2xR]
    split at h <;> (repeat' split) <;> exfin
  · intro v hv h; simp only [offv] at h; simp only [G2xR]
    rcases h with h | h <;> (split at h <;> (repeat' split) <;> exfin)

theorem inv_y2L : Inv f d a k 2 (ofNat (n := n) (G2yL b0 b1 (iter f 2 a) n)) ⟨2, by omega⟩ (n - 2) := by
  apply inv_of_explicit _ _ _ (by omega) (by omega)
  · intro v hv h; simp only [offv] at h; simp only [G2yL]
    split at h <;> (repeat' split) <;> exfin
  · intro v hv h; simp only [offv] at h; simp only [G2yL, prvv, nxtv]
    constructor <;> (split at h <;> (repeat' split) <;> exfin)
  · intro v hv h l hl1 hl2
    have := hfar0 l hl1 hl2; have := hfar1 l hl1 hl2; have := hfar2 l hl1 hl2
    simp only [offv] at h; simp only [G2yL]
    split at h <;> (repeat' split) <;> exfin
  · intro v hv h; simp only [offv] at h; simp only [G2yL]
    rcases h with h | h <;> (split at h <;> (repeat' split) <;> exfin)

theorem inv_y2R : Inv f d a k 2 (ofNat (n := n) (G2yR b0 b1 (iter f 2 a) n)) ⟨0, by omega⟩ (n - 1) := by
  apply inv_of_explicit _ _ _ (by omega) (by omega)
  · intro v hv h; simp only [offv] at h; simp only [G2yR]
    split at h <;> (repeat' split) <;> exfin
  · intro v hv h; simp only [offv] at h; simp only [G2yR, prvv, nxtv]
    constructor <;> (split at h <;> (repeat' split) <;> exfin)
  · intro v hv h l hl1 hl2
    have := hfar0 l hl1 hl2; have := hfar1 l hl1 hl2; have := hfar2 l hl1 hl2
    simp only [offv] at h; simp only [G2yR]
    split at h <;> (repeat' split) <;> exfin
  · intro v hv h; simp only [offv] at h; simp only [G2yR]
    rcases h with h | h <;> (split at h <;> (repeat' split) <;> exfin)

end Step2

/-! ## Attainment -/

theorem seed0_ofNat {n : Nat} (f : α → α) (a : α) :
    seed0 (n := n) f a = ofNat (G0 (iter f 0 a) (iter f 2 a)) := by
  funext w; rfl

/-- exact counters at transition `k+1` for the seed `a_2 a_0^{N-1}`, every `N ≥ k+2`:
    one orbit reads `N-k-1`, the other `N-k-2` (in the paper's scale `N = n+1`). -/
theorem attain_counts {f : α → α} {dx dy : α → Dir} {a : α} {k τ L : Nat}
    (S : SC f dx dy a k τ L) {n : Nat} (hN : k + 2 ≤ n + 1) :
    (Cnt dx (run f dx (seed0 (n := n) f a) k) (iter f k a) = n - k ∧
      Cnt dy (run f dy (seed0 (n := n) f a) k) (iter f k a) = n - k - 1) ∨
    (Cnt dx (run f dx (seed0 (n := n) f a) k) (iter f k a) = n - k - 1 ∧
      Cnt dy (run f dy (seed0 (n := n) f a) k) (iter f k a) = n - k) := by
  have hk3 := S.k3
  have hn : 4 ≤ n := by omega
  have dist := S.dist
  have h01 : iter f 0 a ≠ iter f 1 a := fun e => by have := dist 0 1 (by omega) (by omega) e; omega
  have h02 : iter f 0 a ≠ iter f 2 a := fun e => by have := dist 0 2 (by omega) (by omega) e; omega
  have h12 : iter f 1 a ≠ iter f 2 a := fun e => by have := dist 1 2 (by omega) (by omega) e; omega
  have hfar : ∀ i, i ≤ 2 → ∀ l, 2 < l → l ≤ k → iter f i a ≠ iter f l a :=
    fun i hi l hl1 hl2 e => by have := dist i l (by omega) hl2 e; omega
  have hf0 : f (iter f 0 a) = iter f 1 a := rfl
  have hf1 : f (iter f 1 a) = iter f 2 a := rfl
  have hk2 : k = (k - 2) + 2 := by omega
  -- directions of a_1 (common to both regimes)
  have ha1 : iter f 1 a ≠ a := S.ne_a (by omega)
  have hsame1 : dx (iter f 1 a) = dy (iter f 1 a) := S.same _ ha1
  have hact1 := S.pathActive 1 (by omega)
  have hxa : dx (iter f 0 a) = .L := S.hxa
  have hya : dy (iter f 0 a) = .R := S.hya
  have hactx : ∀ j, j ≤ k → dx (iter f j a) ≠ .off := S.pathActive
  have hacty : ∀ j, j ≤ k → dy (iter f j a) ≠ .off := fun j hj => S.pathActive_y hj
  have x1 : run f dx (seed0 (n := n) f a) 1 = ofNat (G1x (iter f 0 a) (iter f 1 a) (iter f 2 a)) := by
    show step f dx (seed0 f a) = _
    rw [seed0_ofNat]; exact stepx1 h01 h02 h12 hf0 hf1 hn hxa
  have y1 : run f dy (seed0 (n := n) f a) 1 = ofNat (G1y (iter f 0 a) (iter f 1 a) (iter f 2 a) n) := by
    show step f dy (seed0 f a) = _
    rw [seed0_ofNat]; exact stepy1 h01 h02 h12 hf0 hf1 hn hya
  -- final count from an invariant at step 2
  have finish : ∀ (d : α → Dir) (s2 : State α n) (lo : Pos n) (m : Nat),
      (∀ j, j ≤ k → d (iter f j a) ≠ .off) →
      run f d (seed0 (n := n) f a) 2 = s2 → Inv f d a k 2 s2 lo m → k - 1 ≤ m →
      Cnt d (run f d (seed0 (n := n) f a) k) (iter f k a) = m - (k - 2) - 1 := by
    intro d s2 lo m hact h2 I hm
    obtain ⟨lo', I'⟩ := inv_iter dist hact I (k - 2) (by omega) (by omega)
    rw [show 2 + (k - 2) = k by omega] at I'
    rw [hk2, run_add, h2, ← hk2]
    exact I'.cnt (hact k (Nat.le_refl _))
  cases hd1 : dy (iter f 1 a) with
  | off => exact absurd (hsame1.trans hd1) hact1
  | L =>
    have hdx1 : dx (iter f 1 a) = .L := hsame1.trans hd1
    have x2 : run f dx (seed0 (n := n) f a) 2 = ofNat (G2xL (iter f 0 a) (iter f 1 a) (iter f 2 a)) := by
      show step f dx (run f dx (seed0 f a) 1) = _
      rw [x1]; exact stepx2L h01 h02 h12 hf0 hf1 hn hdx1
    have y2 : run f dy (seed0 (n := n) f a) 2 = ofNat (G2yL (iter f 0 a) (iter f 1 a) (iter f 2 a) n) := by
      show step f dy (run f dy (seed0 f a) 1) = _
      rw [y1]; exact stepy2L h01 h02 h12 hf0 hf1 hn hd1
    have cx := finish dx _ _ _ hactx x2
      (inv_x2L h01 h02 h12 hn (hfar 0 (by omega)) (hfar 1 (by omega)) (hfar 2 (by omega))) (by omega)
    have cy := finish dy _ _ _ hacty y2
      (inv_y2L h01 h02 h12 hn (hfar 0 (by omega)) (hfar 1 (by omega)) (hfar 2 (by omega))) (by omega)
    left; constructor <;> omega
  | R =>
    have hdx1 : dx (iter f 1 a) = .R := hsame1.trans hd1
    have x2 : run f dx (seed0 (n := n) f a) 2 = ofNat (G2xR (iter f 0 a) (iter f 1 a) (iter f 2 a) n) := by
      show step f dx (run f dx (seed0 f a) 1) = _
      rw [x1]; exact stepx2R h01 h02 h12 hf0 hf1 hn hdx1
    have y2 : run f dy (seed0 (n := n) f a) 2 = ofNat (G2yR (iter f 0 a) (iter f 1 a) (iter f 2 a) n) := by
      show step f dy (run f dy (seed0 f a) 1) = _
      rw [y1]; exact stepy2R h01 h02 h12 hf0 hf1 hn hd1
    have cx := finish dx _ _ _ hactx x2
      (inv_x2R h01 h02 h12 hn (hfar 0 (by omega)) (hfar 1 (by omega)) (hfar 2 (by omega))) (by omega)
    have cy := finish dy _ _ _ hacty y2
      (inv_y2R h01 h02 h12 hn (hfar 0 (by omega)) (hfar 1 (by omega)) (hfar 2 (by omega))) (by omega)
    right; constructor <;> omega


end HSC
