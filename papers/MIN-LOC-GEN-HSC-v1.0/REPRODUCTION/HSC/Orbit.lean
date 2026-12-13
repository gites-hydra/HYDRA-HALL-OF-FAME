/-
  Module 3/6: forward orbit of `a` (tail τ, cycle L), the SC zone (certificate form and the
  raw contract form, with a proof that both are equivalent), ancestor classes `U_m`,
  downstream sets `D_p`, and the "walk with a repetition covers the cycle" lemma.
-/
import HSC.Dynamics

namespace HSC

open Classical

set_option linter.unusedSectionVars false

variable {α : Type} [DecidableEq α]

/-- Tail/cycle certificate of the forward orbit `a_i = iter f i a`:
    `a_0 … a_{τ+L-1}` pairwise distinct and `f(a_{τ+L-1}) = a_τ`. -/
structure OrbitCert (f : α → α) (a : α) (τ L : Nat) : Prop where
  tau1 : 1 ≤ τ
  L1 : 1 ≤ L
  distinct : ∀ i j, i < τ + L → j < τ + L → iter f i a = iter f j a → i = j
  close : iter f (τ + L) a = iter f τ a

/-- The SC zone in certificate form (HO §3): shortest active path `a_0 … a_k = c`, `k ≥ 3`,
    tail `τ ≥ 1`, cycle `L`, `1 ≤ τ ≤ k < τ+L`, `L ≤ k`, whole path and whole cycle active,
    masks differ only by the orientation of `a` (`L` in x, `R` in y). Nothing is assumed
    about other letters or side branches. -/
structure SC (f : α → α) (dx dy : α → Dir) (a : α) (k τ L : Nat) : Prop where
  nofix : ∀ j, f j ≠ j
  hxa : dx a = .L
  hya : dy a = .R
  same : ∀ j, j ≠ a → dx j = dy j
  orbit : OrbitCert f a τ L
  k3 : 3 ≤ k
  tauk : τ ≤ k
  kcyc : k < τ + L
  Lk : L ≤ k
  pathActive : ∀ j, j ≤ k → dx (iter f j a) ≠ .off
  cycActive : ∀ j, τ ≤ j → j < τ + L → dx (iter f j a) ≠ .off

/-- The SC zone in raw contract form (P1B/03 §2, P2/02): `k` = shortest distance from `a`
    to `c`, `c` on a cycle of minimal period `Lc` all of whose letters are active,
    `Lc ≤ k`, `k ≥ 3`, path active. No tail length is mentioned. -/
structure RawSC (f : α → α) (dx dy : α → Dir) (a c : α) (k Lc : Nat) : Prop where
  nofix : ∀ j, f j ≠ j
  hxa : dx a = .L
  hya : dy a = .R
  same : ∀ j, j ≠ a → dx j = dy j
  k3 : 3 ≤ k
  reach : iter f k a = c
  shortest : ∀ j, j < k → iter f j a ≠ c
  pathActive : ∀ j, j ≤ k → dx (iter f j a) ≠ .off
  per1 : 1 ≤ Lc
  per : iter f Lc c = c
  minper : ∀ u, 1 ≤ u → u < Lc → iter f u c ≠ c
  cycActive : ∀ u, u < Lc → dx (iter f u c) ≠ .off
  Lk : Lc ≤ k

section OrbitFacts

variable {f : α → α} {a : α} {τ L : Nat} (O : OrbitCert f a τ L)
include O

theorem OrbitCert.periodic : ∀ j, τ ≤ j → iter f (j + L) a = iter f j a := by
  intro j hj
  have e1 : j + L = (j - τ) + (τ + L) := by omega
  have e2 : j = (j - τ) + τ := by omega
  rw [e1, iter_add, O.close, ← iter_add, ← e2]

theorem OrbitCert.norm : ∀ j, ∃ j', j' < τ + L ∧ iter f j a = iter f j' a ∧
    (τ ≤ j → τ ≤ j') ∧ (j < τ + L → j' = j) := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    by_cases h : j < τ + L
    · exact ⟨j, h, rfl, id, fun _ => rfl⟩
    · obtain ⟨j', h1, h2, h3, _⟩ := ih (j - L) (by have := O.tau1; have := O.L1; omega)
      refine ⟨j', h1, ?_, fun _ => h3 (by omega), fun h' => absurd h' h⟩
      rw [← h2]
      have := O.periodic (j - L) (by omega)
      rw [show j - L + L = j by omega] at this
      exact this

theorem OrbitCert.tail_unique : ∀ j m, m < τ → iter f j a = iter f m a → j = m := by
  intro j m hm h
  obtain ⟨j', h1, h2, h3, h4⟩ := O.norm j
  have := O.distinct j' m h1 (by omega) (h2 ▸ h)
  by_cases hj : j < τ + L
  · rw [h4 hj] at this; exact this
  · have := h3 (by omega); omega

def InFwd (f : α → α) (a : α) (b : α) : Prop := ∃ j, iter f j a = b

theorem OrbitCert.fwd_norm {b : α} (h : InFwd f a b) : ∃ j, j < τ + L ∧ iter f j a = b := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨j', h1, h2, _, _⟩ := O.norm j
  exact ⟨j', h1, h2 ▸ hj⟩

omit O in
theorem fwd_f {b : α} (h : InFwd f a b) : InFwd f a (f b) := by
  obtain ⟨j, hj⟩ := h; exact ⟨j+1, by rw [iter_succ, hj]⟩

omit O in
theorem fwd_A (j : Nat) : InFwd f a (iter f j a) := ⟨j, rfl⟩

/-- no predecessor of `a` lies in its forward orbit (`a` is a tail letter) -/
theorem OrbitCert.pred_a {b : α} (h : InFwd f a b) : f b ≠ a := by
  obtain ⟨j, hj⟩ := h
  intro e
  have := O.tail_unique (j+1) 0 O.tau1 (by rw [iter_succ, hj, e]; rfl)
  omega

/-- the only predecessor of a tail letter `a_i` (`1 ≤ i < τ`) inside `fwd(a)` is `a_{i-1}` -/
theorem OrbitCert.pred_tail {i : Nat} (hi1 : 1 ≤ i) (hi : i < τ) {b : α} (h : InFwd f a b)
    (hb : f b = iter f i a) : b = iter f (i-1) a := by
  obtain ⟨j, hj⟩ := h
  have := O.tail_unique (j+1) i hi (by rw [iter_succ, hj, hb])
  rw [← hj, show j = i - 1 by omega]

/-- ancestor class `U_m = {b | ∃ r, f^r b = a_m}` (all ancestors, no activity condition) -/
def U (f : α → α) (a : α) (m : Nat) (b : α) : Prop := ∃ r, iter f r b = iter f m a

omit O in
theorem U_pred {m : Nat} {b : α} (h : U f a m (f b)) : U f a m b := by
  obtain ⟨r, hr⟩ := h; exact ⟨r+1, by rw [iter_succ']; exact hr⟩

omit O in
theorem U_self (m : Nat) : U f a m (iter f m a) := ⟨0, rfl⟩

omit O in
/-- the only exit edge of `U_m` (m < τ) is `a_m → a_{m+1}` -/
theorem U_exit {m : Nat} {b : α} (h : U f a m b) (h' : ¬ U f a m (f b)) : b = iter f m a := by
  obtain ⟨r, hr⟩ := h
  cases r with
  | zero => exact hr
  | succ r => exact absurd ⟨r, by rw [← iter_succ']; exact hr⟩ h'

theorem OrbitCert.U_A {m : Nat} (hm : m < τ) (l : Nat) : U f a m (iter f l a) ↔ l ≤ m := by
  constructor
  · intro ⟨r, hr⟩
    rw [← iter_add] at hr
    have := O.tail_unique (r + l) m hm hr
    omega
  · intro hl
    refine ⟨m - l, ?_⟩
    rw [← iter_add, show m - l + l = m by omega]

omit O in
theorem U_mono {m m' : Nat} (hmm : m ≤ m') {b : α} (h : U f a m b) : U f a m' b := by
  obtain ⟨r, hr⟩ := h
  refine ⟨(m' - m) + r, ?_⟩
  rw [iter_add, hr, ← iter_add, show m' - m + m = m' by omega]

theorem OrbitCert.U_fwd {m : Nat} (hm : m < τ) {b : α} (h1 : U f a m b) (h2 : InFwd f a b) :
    ∃ l, l ≤ m ∧ b = iter f l a := by
  obtain ⟨l, _, hl⟩ := O.fwd_norm h2
  exact ⟨l, (O.U_A hm l).mp (hl ▸ h1), hl.symm⟩

/-- downstream set `D_p = {a_j | j ≥ p+1}` -/
def Dn (f : α → α) (a : α) (p : Nat) (b : α) : Prop := ∃ j, p + 1 ≤ j ∧ iter f j a = b

theorem OrbitCert.a_notin_Dn (p : Nat) : ¬ Dn f a p a := by
  intro ⟨j, hj, e⟩
  have := O.tail_unique j 0 O.tau1 (by rw [e]; rfl)
  omega

/-- inflow into `D_p` from outside comes from outside `fwd(a)` or from `a_p` -/
theorem OrbitCert.Dn_inflow {p : Nat} (hp : p < τ) {b : α} (h1 : ¬ Dn f a p b)
    (h2 : Dn f a p (f b)) : ¬ InFwd f a b ∨ b = iter f p a := by
  by_cases hf : InFwd f a b
  · right
    obtain ⟨l, hl, hb⟩ := O.fwd_norm hf
    have hlp : l ≤ p := by
      refine Classical.byContradiction fun h => h1 ⟨l, by omega, hb⟩
    obtain ⟨j, hj, e⟩ := h2
    rw [← hb, show f (iter f l a) = iter f (l+1) a from rfl] at e
    by_cases h3 : l + 1 < τ
    · have := O.tail_unique j (l+1) h3 e
      rw [← hb, show l = p by omega]
    · rw [← hb, show l = p by omega]
  · left; exact hf

end OrbitFacts

/-! ## SC consequences -/

section SCFacts

variable {f : α → α} {dx dy : α → Dir} {a : α} {k τ L : Nat}

theorem SC.L2 (S : SC f dx dy a k τ L) : 2 ≤ L := by
  have := S.tauk; have := S.kcyc
  refine Classical.byContradiction fun h => ?_
  have hL : L = 1 := by omega
  have := S.orbit.close
  rw [hL, show τ + 1 = τ + 1 from rfl, iter_succ] at this
  exact S.nofix _ this

theorem SC.contrast (S : SC f dx dy a k τ L) : Contrast dx dy a :=
  ⟨S.same, by rw [S.hxa, S.hya]; simp⟩

theorem SC.ne_a (S : SC f dx dy a k τ L) {j : Nat} (hj : 1 ≤ j) : iter f j a ≠ a := by
  intro e
  have := S.orbit.tail_unique j 0 S.orbit.tau1 (by rw [e]; rfl)
  omega

/-- path activity holds in both regimes -/
theorem SC.pathActive_y (S : SC f dx dy a k τ L) {j : Nat} (hj : j ≤ k) :
    dy (iter f j a) ≠ .off := by
  by_cases h0 : j = 0
  · subst h0; show dy a ≠ .off; rw [S.hya]; simp
  · rw [← S.same _ (S.ne_a (by omega))]; exact S.pathActive j hj

end SCFacts

/-! ## A backward walk with a repetition covers the whole cycle -/

theorem walk_cycle {f : α → α} {a : α} {τ L k : Nat} (O : OrbitCert f a τ L)
    (hτk : τ ≤ k) (hk : k < τ + L) (b0 : α) (hb0 : iter f k b0 = iter f k a)
    (hrep : ∃ m m', m < m' ∧ m' ≤ k ∧ iter f m b0 = iter f m' b0) :
    ∀ j, τ ≤ j → j < τ + L → ∃ u, u ≤ k ∧ iter f u b0 = iter f j a := by
  obtain ⟨m, m', hmm, hm'k, hrep⟩ := hrep
  intro j hj1 hj2
  let e := iter f m b0
  let p := m' - m
  have hp : iter f p e = e := by
    show iter f (m' - m) (iter f m b0) = iter f m b0
    rw [← iter_add, show m' - m + m = m' by omega]; exact hrep.symm
  have hc : iter f k a = iter f (k - m) e := by
    show iter f k a = iter f (k - m) (iter f m b0)
    rw [← iter_add, show k - m + m = k by omega, hb0]
  have hj : iter f j a = iter f (j + L - k) (iter f k a) := by
    rw [← iter_add, show j + L - k + k = j + L by omega, O.periodic j hj1]
  refine ⟨(j + L - k + (k - m)) % p + m, ?_, ?_⟩
  · have := Nat.mod_lt (j + L - k + (k - m)) (show 0 < p by omega)
    omega
  · rw [hj, hc, ← iter_add, iter_mod f p e hp, iter_add]

/-! ## Raw contract ⇔ certificate (both directions) -/

theorem sc_of_raw {f : α → α} {dx dy : α → Dir} {a c : α} {k Lc : Nat}
    (R : RawSC f dx dy a c k Lc) : ∃ τ, SC f dx dy a k τ Lc ∧ c = iter f k a := by
  -- the cycle of c
  let InZ : α → Prop := fun b => ∃ r, r < Lc ∧ iter f r c = b
  have orbZ : ∀ u, InZ (iter f u c) := fun u =>
    ⟨u % Lc, Nat.mod_lt _ (by have := R.per1; omega), (iter_mod f Lc c R.per u).symm⟩
  have closZ : ∀ b u, InZ b → InZ (iter f u b) := by
    intro b u ⟨r, _, hr⟩; rw [← hr, ← iter_add]; exact orbZ _
  have perZ : ∀ b, InZ b → iter f Lc b = b := by
    intro b ⟨r, _, hr⟩; rw [← hr, ← iter_add, Nat.add_comm, iter_add, R.per]
  have backZ : ∀ b, InZ b → ∃ v, v ≤ Lc ∧ iter f v b = c := by
    intro b ⟨r, hr, hb⟩
    refine ⟨Lc - r, by omega, ?_⟩
    rw [← hb, ← iter_add, show Lc - r + r = Lc by omega, R.per]
  have minZ : ∀ b u, InZ b → 1 ≤ u → u < Lc → iter f u b ≠ b := by
    intro b u hb hu1 hu2 e
    obtain ⟨v, _, hv⟩ := backZ b hb
    apply R.minper u hu1 hu2
    rw [← hv, ← iter_add, Nat.add_comm, iter_add, e]
  -- τ = first index of the orbit of a inside the cycle of c
  have hk : InZ (iter f k a) := ⟨0, by have := R.per1; omega, by rw [R.reach]; rfl⟩
  obtain ⟨τ, hτ, hτmin⟩ := exists_least (fun j => InZ (iter f j a)) k hk
  have hτk : τ ≤ k := by
    refine Classical.byContradiction fun h => hτmin k (by omega) hk
  have inZ_after : ∀ j, τ ≤ j → InZ (iter f j a) := by
    intro j hj; rw [show j = (j - τ) + τ by omega, iter_add]; exact closZ _ _ hτ
  have hτ1 : 1 ≤ τ := by
    refine Classical.byContradiction fun h => ?_
    have h0 : τ = 0 := by omega
    rw [h0] at hτ
    obtain ⟨v, hv, hva⟩ := backZ _ hτ
    -- iter v a = c with v ≤ Lc ≤ k
    have hvk : k ≤ v := by
      refine Classical.byContradiction fun h' => R.shortest v (by omega) hva
    have hv0 : v = k := by have := R.Lk; omega
    obtain ⟨r, hr, hra⟩ := hτ
    -- a = iter r c, iter (Lc - r) a = c, so Lc - r = v = k ≥ Lc ⇒ r = 0, a = c
    have : r = 0 := by
      have e1 : iter f (Lc - r) (iter f 0 a) = c := by
        rw [← hra, ← iter_add, show Lc - r + r = Lc by omega, R.per]
      have hle : k ≤ Lc - r := by
        refine Classical.byContradiction fun h' => R.shortest (Lc - r) (by omega) ?_
        exact e1
      have := R.Lk; omega
    subst this
    have : iter f 0 a = c := by rw [← hra]; rfl
    exact R.shortest 0 (by have := R.k3; omega) this
  have hkc : k < τ + Lc := by
    obtain ⟨r, hr, hra⟩ := hτ
    by_cases r0 : r = 0
    · subst r0
      have : iter f τ a = c := by rw [← hra]; rfl
      have : k ≤ τ := Classical.byContradiction fun h => R.shortest τ (by omega) this
      have := R.per1; omega
    · have e1 : iter f (τ + (Lc - r)) a = c := by
        rw [Nat.add_comm, iter_add, ← hra, ← iter_add, show Lc - r + r = Lc by omega, R.per]
      have : k ≤ τ + (Lc - r) :=
        Classical.byContradiction fun h => R.shortest _ (by omega) e1
      omega
  have close : iter f (τ + Lc) a = iter f τ a := by
    rw [Nat.add_comm, iter_add]; exact perZ _ hτ
  have distinct : ∀ i j, i < τ + Lc → j < τ + Lc → iter f i a = iter f j a → i = j := by
    -- symmetric reduction to i < j
    have key : ∀ i j, i < j → j < τ + Lc → iter f i a = iter f j a → False := by
      intro i j hij hj e
      by_cases hjt : τ ≤ j
      · by_cases hit : τ ≤ i
        · apply minZ (iter f i a) (j - i) (inZ_after i hit) (by omega) (by omega)
          rw [← iter_add, show j - i + i = j by omega]; exact e.symm
        · exact hτmin i (by omega) (e ▸ inZ_after j hjt)
      · -- both in the tail part: a_i is periodic, hence on the cycle of c
        have hper : iter f (j - i) (iter f i a) = iter f i a := by
          rw [← iter_add, show j - i + i = j by omega]; exact e.symm
        have hreach : iter f (k - i) (iter f i a) = c := by
          rw [← iter_add, show k - i + i = k by omega]; exact R.reach
        have hz : InZ (iter f i a) := by
          have h1 := iter_period f (j - i) (iter f i a) hper k
          have hge : k - i ≤ (j - i) * k := by
            have : 1 ≤ j - i := by omega
            have := Nat.mul_le_mul_right k this
            omega
          rw [← h1, show (j - i) * k = ((j - i) * k - (k - i)) + (k - i) by omega, iter_add,
            hreach]
          exact orbZ _
        exact hτmin i (by omega) hz
    intro i j hi hj e
    by_cases h : i = j
    · exact h
    · by_cases h' : i < j
      · exact (key i j h' hj e).elim
      · exact (key j i (by omega) hi e.symm).elim
  refine ⟨τ, ⟨R.nofix, R.hxa, R.hya, R.same, ⟨hτ1, R.per1, distinct, close⟩, R.k3, hτk, hkc, R.Lk,
    R.pathActive, ?_⟩, R.reach.symm⟩
  intro j hj1 hj2
  obtain ⟨r, hr, hra⟩ := inZ_after j hj1
  rw [← hra]; exact R.cycActive r hr

theorem raw_of_sc {f : α → α} {dx dy : α → Dir} {a : α} {k τ L : Nat}
    (S : SC f dx dy a k τ L) : RawSC f dx dy a (iter f k a) k L := by
  have O := S.orbit
  have hL := S.L2
  refine ⟨S.nofix, S.hxa, S.hya, S.same, S.k3, rfl, ?_, S.pathActive, by omega, ?_, ?_, ?_, S.Lk⟩
  · intro j hj e
    have := O.distinct j k (by have := S.kcyc; omega) S.kcyc e
    omega
  · rw [← iter_add, Nat.add_comm, O.periodic k S.tauk]
  · intro u hu1 hu2 e
    rw [← iter_add] at e
    obtain ⟨j', h1, h2, h3, h4⟩ := O.norm (u + k)
    rw [h2] at e
    have := O.distinct j' k h1 S.kcyc e
    -- j' = k, but u + k normalises to an index ≠ k
    by_cases hlt : u + k < τ + L
    · rw [h4 hlt] at this; omega
    · -- u + k ≥ τ + L: a_{u+k} = a_{u+k-L}, index in [τ, k)
      have hper := O.periodic (u + k - L) (by have := S.tauk; omega)
      rw [show u + k - L + L = u + k by omega] at hper
      have := O.distinct (u + k - L) k (by omega) S.kcyc (by rw [← hper, h2, e])
      omega
  · intro u hu
    rw [← iter_add]
    obtain ⟨j', h1, h2, h3, _⟩ := O.norm (u + k)
    rw [h2]
    exact S.cycActive j' (h3 (by have := S.tauk; omega)) h1

/-- the raw SC contract and the certificate form are equivalent (both directions) -/
theorem raw_iff_sc {f : α → α} {dx dy : α → Dir} {a c : α} {k L : Nat} :
    RawSC f dx dy a c k L ↔ ∃ τ, SC f dx dy a k τ L ∧ c = iter f k a := by
  constructor
  · exact sc_of_raw
  · intro ⟨τ, S, hc⟩; subst hc; exact raw_of_sc S

end HSC
