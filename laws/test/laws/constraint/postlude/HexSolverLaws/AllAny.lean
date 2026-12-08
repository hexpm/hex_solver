module

public import Lynx
public import HexSolverLaws.UnionValid

@[expose] public section

open Lynx

/-!
`HexSolver.Constraint.allows_all?/2` and `allows_any?/2` on the constraints
`constraint?/1` accepts. A range allows the versions from the smallest one it
allows, `loWit`, up to its limit, `hiLim`, the smallest version above them.
Bounds in the canonical form of `Range.normalize/1` are equal exactly when
these versions are, and `allows_lower?/2` and `allows_higher?/2` compare them.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

/-! ### The versions a range allows -/

/-- The smallest version above every version a maximum allows, `none` when there is none. -/
def hiLim : Option VS → Bool → Option VS
  | none, _ => none
  | some h, true => some (nextV h)
  | some h, false => some h

/-- The version is below a limit. -/
def belowL (v : VS) : Option VS → Prop
  | none => True
  | some x => vc v x = .lt

theorem vc_gt_lt {a b : VS} (h : vc a b = .gt) : vc b a = .lt := by rw [vc_swap, h]; rfl

theorem vc_lt_gt {a b : VS} (h : vc a b = .lt) : vc b a = .gt := by rw [vc_swap, h]; rfl

theorem vc_not_gt {a b : VS} (h : vc a b ≠ .lt) : vc b a ≠ .gt := by
  rw [vc_swap]; revert h; cases vc a b <;> simp [Ordering.swap]

theorem vc_irrefl {a b : VS} (h1 : vc a b = .lt) (h2 : vc b a ≠ .gt) : False := by
  rw [vc_swap, h1] at h2; exact h2 rfl

theorem lowOK_iff (lo : Option VS) (il : Bool) (v : VS) (hb : bok lo) (hv : VOK v) :
    lowOK lo il v = true ↔ vc (loWit lo il) v ≠ .gt := by
  cases lo with
  | none => simp [lowOK, loWit, min_least v hv]
  | some m =>
    have hm : VOK m := hb
    cases il
    · simp only [loWit]
      rw [next_iff m v hm.2.2.2 hv.2.2.2]
      simp only [lowOK]
      cases vc m v <;> simp
    · simp only [lowOK, loWit]
      cases vc m v <;> simp

theorem highOK_iff (hi : Option VS) (ih : Bool) (v : VS) (hb : bok hi) (hv : VOK v) :
    highOK hi ih v = true ↔ belowL v (hiLim hi ih) := by
  cases hi with
  | none => simp [highOK, hiLim, belowL]
  | some h =>
    have hh : VOK h := hb
    cases ih
    · simp only [highOK, hiLim, belowL]
      cases vc v h <;> simp
    · simp only [highOK, hiLim, belowL]
      constructor
      · intro a
        have le : vc v h ≠ .gt := by revert a; cases vc v h <;> simp
        exact vc_le_lt le (next_lt h hh.2.2.2)
      · intro a
        cases e : vc v h
        · rfl
        · rfl
        · have := next_least h v hh.2.2.2 hv.2.2.2 (vc_gt_lt e)
          exact absurd a (by intro x; exact vc_irrefl x this)

/-! ### Bounds in canonical form -/

theorem namedPred_nextV (a : VS) (ha : VOK a) : namedPred (nextV a) = if strPre a then none else some a := by
  unfold namedPred
  rw [pred_next a ha]

theorem canonLo_none {il : Bool} (h : normLo none il = (none, il)) : il = false := by
  simp [normLo] at h; exact h

theorem canonLo_incl {m : VS} (h : normLo (some m) true = (some m, true)) :
    isMinV m = false ∧ namedPred m = none := by
  simp only [normLo] at h
  split at h
  · simp at h
  · rename_i nm
    refine ⟨by simpa using nm, ?_⟩
    split at h
    · simp at h
    · assumption

theorem canonLo_excl {m : VS} (h : normLo (some m) false = (some m, false)) : strPre m = false := by
  simp only [normLo] at h
  split at h
  · simp at h
  · rename_i s; simpa using s

theorem canonHi_none {ih : Bool} (h : normHi none ih = some (none, ih)) : ih = false := by
  simp [normHi] at h; exact h

theorem canonHi_incl {m : VS} (h : normHi (some m) true = some (some m, true)) : strPre m = false := by
  simp only [normHi] at h
  split at h
  · simp at h
  · rename_i s; simpa using s

theorem canonHi_excl {m : VS} (h : normHi (some m) false = some (some m, false)) :
    isMinV m = false ∧ namedPred m = none := by
  simp only [normHi] at h
  split at h
  · simp at h
  · rename_i nm
    refine ⟨by simpa using nm, ?_⟩
    split at h
    · simp at h
    · assumption

theorem next_mono {a b : VS} (ha : VOK a) (hb : VOK b) (h : vc a b = .lt) : vc (nextV a) (nextV b) = .lt :=
  vc_le_lt (next_least a b ha.2.2.2 hb.2.2.2 h) (next_lt b hb.2.2.2)

theorem next_cmp (a b : VS) (ha : VOK a) (hb : VOK b) : vc (nextV a) (nextV b) = vc a b := by
  cases e : vc a b
  · exact next_mono ha hb e
  · rw [vs_eq ha.2.2.2 hb.2.2.2 e, vc_refl]
  · have := next_mono hb ha (vc_gt_lt e)
    exact vc_lt_gt this

theorem minV_lt {m : VS} (hm : VOK m) (h : isMinV m = false) : vc minV m = .lt := by
  apply lt_of_le_ne minV_ok.2.2.2 hm.2.2.2 (min_least m hm)
  intro e; subst e; simp [isMinV, minV, Term.properList?, isZero] at h

/-- `allows_lower?/2` on minimums in canonical form compares their smallest versions. -/
theorem alower_wit (l r : RM) (cl : normLo l.lo l.il = (l.lo, l.il)) (cr : normLo r.lo r.il = (r.lo, r.il))
    (lk : bok l.lo) (rk : bok r.lo) : alower l r = true ↔ vc (loWit l.lo l.il) (loWit r.lo r.il) = .lt := by
  obtain ⟨lo, hi, il, ih, alt⟩ := l
  obtain ⟨lo', hi', il', ih', alt'⟩ := r
  simp only at cl cr lk rk ⊢
  cases lo with
  | none =>
    obtain rfl := canonLo_none cl
    cases lo' with
    | none => simp [alower, loWit, vc_refl]
    | some b =>
      have hb : VOK b := rk
      simp only [alower, true_iff]
      cases il'
      · exact vc_le_lt (min_least b hb) (next_lt b hb.2.2.2)
      · exact minV_lt hb (canonLo_incl cr).1
  | some a =>
    have ha : VOK a := lk
    cases lo' with
    | none =>
      obtain rfl := canonLo_none cr
      simp only [alower, Bool.false_eq_true, false_iff]
      intro h
      exact vc_irrefl h (min_least _ (loWit_ok (some a) il ha))
    | some b =>
      have hb : VOK b := rk
      cases il <;> cases il' <;> simp only [alower, loWit]
      · rw [next_cmp a b ha hb]; cases e : vc a b <;> simp
      · -- `> a` and `>= b`
        have nb := (canonLo_incl cr).2
        constructor
        · intro h
          have ab : vc a b = .lt := by revert h; cases vc a b <;> simp
          apply lt_of_le_ne (nextV_ok ha).2.2.2 hb.2.2.2 (next_least a b ha.2.2.2 hb.2.2.2 ab)
          intro e
          rw [← e, namedPred_nextV a ha, canonLo_excl cl] at nb
          simp at nb
        · intro h
          have := vc_lt_trans' (next_lt a ha.2.2.2) h
          simp [this]
      · -- `>= a` and `> b`
        constructor
        · intro h
          have ab : vc a b ≠ .gt := by revert h; cases vc a b <;> simp
          exact vc_le_lt ab (next_lt b hb.2.2.2)
        · intro h
          cases e : vc a b
          · rfl
          · rfl
          · have := next_least b a hb.2.2.2 ha.2.2.2 (vc_gt_lt e)
            exact absurd h (fun x => vc_irrefl x this)
      · cases e : vc a b <;> simp

/-- The limits of maximums. -/
def limGT : Option VS → Option VS → Prop
  | none, some _ => True
  | some x, some y => vc x y = .gt
  | _, none => False

/-- `allows_higher?/2` on maximums in canonical form compares their limits. -/
theorem ahigher_lim (l r : RM) (cl : normHi l.hi l.ih = some (l.hi, l.ih))
    (cr : normHi r.hi r.ih = some (r.hi, r.ih)) (lk : bok l.hi) (rk : bok r.hi) :
    ahigher l r = true ↔ limGT (hiLim l.hi l.ih) (hiLim r.hi r.ih) := by
  obtain ⟨lo, hi, il, ih, alt⟩ := l
  obtain ⟨lo', hi', il', ih', alt'⟩ := r
  simp only at cl cr lk rk ⊢
  cases hi with
  | none =>
    obtain rfl := canonHi_none cl
    cases hi' with
    | none => simp [ahigher, hiLim, limGT]
    | some b => cases ih' <;> simp [ahigher, hiLim, limGT]
  | some a =>
    have ha : VOK a := lk
    cases hi' with
    | none =>
      obtain rfl := canonHi_none cr
      cases ih <;> simp [ahigher, hiLim, limGT]
    | some b =>
      have hb : VOK b := rk
      cases ih <;> cases ih' <;> simp only [ahigher, hiLim, limGT]
      · cases e : vc a b <;> simp
      · -- `< a` and `<= b`
        have na := (canonHi_excl cl).2
        constructor
        · intro h
          have ab : vc a b = .gt := by revert h; cases vc a b <;> simp
          have le := next_least b a hb.2.2.2 ha.2.2.2 (vc_gt_lt ab)
          have lt : vc (nextV b) a = .lt := by
            apply lt_of_le_ne (nextV_ok hb).2.2.2 ha.2.2.2 le
            intro e
            rw [← e, namedPred_nextV b hb, canonHi_incl cr] at na
            simp at na
          exact vc_lt_gt lt
        · intro h
          have := vc_lt_trans' (next_lt b hb.2.2.2) (vc_gt_lt h)
          simp [vc_lt_gt this]
      · -- `<= a` and `< b`
        constructor
        · intro h
          have ab : vc a b ≠ .lt := by revert h; cases vc a b <;> simp
          exact vc_lt_gt (vc_le_lt (vc_not_gt ab) (next_lt a ha.2.2.2))
        · intro h
          cases e : vc a b
          · have := next_least a b ha.2.2.2 hb.2.2.2 e
            exact absurd (vc_gt_lt h) (fun x => vc_irrefl x this)
          · rfl
          · rfl
      · rw [next_cmp a b ha hb]; cases e : vc a b <;> simp

theorem hiLim_ok (hi : Option VS) (ih : Bool) (hb : bok hi) (x : VS) (h : hiLim hi ih = some x) : VOK x := by
  cases hi with
  | none => simp [hiLim] at h
  | some m =>
    have hm : VOK m := hb
    cases ih <;> simp [hiLim] at h <;> subst h
    · exact hm
    · exact nextV_ok hm

/-! ### Ranges in canonical form -/

theorem loWit_mem (r : RM) (hc : CanonR r) (hk : r.ok) : allowsR r (loWit r.lo r.il) = true := by
  obtain ⟨v, -, hv, -, -, av, -⟩ := two_of_canon r hc hk
  simp only [allowsR, Bool.and_eq_true] at av ⊢
  refine ⟨loWit_low r.lo r.il hk.1, ?_⟩
  have le := (lowOK_iff r.lo r.il v hk.1 hv).mp av.1
  cases e : vc (loWit r.lo r.il) v
  · exact highOK_mono av.2 e
  · rw [highOK_congr _ _ e]; exact av.2
  · exact absurd e le

/-- A range in canonical form allows the versions of another one exactly when
`allows_all?/2` says so. -/
theorem sub_range (l r : RM) (lc : CanonR l) (rc : CanonR r) (lk : l.ok) (rk : r.ok) :
    (!alower r l && !ahigher r l) = true ↔ SubR r l := by
  constructor
  · intro h v hv av
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [allowsR, Bool.and_eq_true] at av ⊢
    exact ⟨low_sub l r v h.1 av.1, high_sub l r v h.2 av.2⟩
  · intro sub
    have wr := loWit_mem r rc rk
    have wk := loWit_ok r.lo r.il rk.1
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ?_⟩
    · cases e : alower r l
      · rfl
      · have lt := (alower_wit r l rc.1 lc.1 rk.1 lk.1).mp e
        have := sub _ wk wr
        simp only [allowsR, Bool.and_eq_true] at this
        have := (lowOK_iff l.lo l.il _ lk.1 wk).mp this.1
        exact (vc_irrefl lt this).elim
    · cases e : ahigher r l
      · rfl
      · have gt := (ahigher_lim r l rc.2.1 lc.2.1 rk.2 lk.2).mp e
        exfalso
        have wlim : belowL (loWit r.lo r.il) (hiLim r.hi r.ih) := by
          have := wr
          simp only [allowsR, Bool.and_eq_true] at this
          exact (highOK_iff r.hi r.ih _ rk.2 wk).mp this.2
        cases hl : hiLim l.hi l.ih with
        | none => rw [hl] at gt; cases hr : hiLim r.hi r.ih <;> rw [hr] at gt <;> exact gt
        | some x =>
          have hx : VOK x := hiLim_ok l.hi l.ih lk.2 x hl
          -- the larger of the smallest version of `r` and the limit of `l`
          let v := if vc (loWit r.lo r.il) x = .lt then x else loWit r.lo r.il
          have hv : VOK v := by simp only [v]; split <;> assumption
          have vx : vc x v ≠ .gt := by
            simp only [v]; split
            · simp [vc_refl]
            · rename_i h; exact vc_not_gt h
          have wv : vc (loWit r.lo r.il) v ≠ .gt := by
            simp only [v]; split
            · rename_i h; simp [h]
            · simp [vc_refl]
          have inr : allowsR r v = true := by
            simp only [allowsR, Bool.and_eq_true]
            refine ⟨(lowOK_iff r.lo r.il v rk.1 hv).mpr wv, (highOK_iff r.hi r.ih v rk.2 hv).mpr ?_⟩
            cases hr : hiLim r.hi r.ih with
            | none => trivial
            | some y =>
              rw [hl, hr] at gt
              rw [hr] at wlim
              simp only [belowL, limGT] at gt wlim ⊢
              simp only [v]; split
              · exact vc_gt_lt gt
              · exact wlim
          have := sub v hv inr
          simp only [allowsR, Bool.and_eq_true] at this
          have := (highOK_iff l.hi l.ih v lk.2 hv).mp this.2
          rw [hl] at this
          exact vc_irrefl this vx

/-- Two ranges in canonical form overlap exactly when `allows_any?/2` says so. -/
theorem meet_range (l r : RM) (lc : goodR l) (rc : goodR r) :
    anyR l r = true ↔ ∃ v, VOK v ∧ allowsR l v = true ∧ allowsR r v = true := by
  obtain ⟨c, hc, -⟩ := intersect_model l r minV minV_ok lc.2 rc.2
  have model : ∀ v, VOK v → allowsC c v = (allowsR l v && allowsR r v) := by
    intro v hv
    obtain ⟨c', hc', m⟩ := intersect_model l r v hv lc.2 rc.2
    rw [hc] at hc'
    cases hc'
    exact m
  have ie := intersect_empty l r lc.valid rc.valid lc.1 rc.1 c hc
  constructor
  · intro a
    simp only [anyR, Bool.and_eq_true, Bool.not_eq_true'] at a
    rw [a.1, a.2] at ie
    rcases intersectR_canon l r c hc lc.2 rc.2 with rfl | h
    · simp [CM.isEmpty] at ie
    · obtain ⟨v, hv, av⟩ := canonP_nonE h
      rw [allows_toR' c (canonP_isPiece h), model v hv, Bool.and_eq_true] at av
      exact ⟨v, hv, av.1, av.2⟩
  · intro ⟨v, hv, al, ar⟩
    simp only [anyR, Bool.and_eq_true, Bool.not_eq_true']
    simp only [allowsR, Bool.and_eq_true] at al ar
    refine ⟨?_, ?_⟩
    · cases s : slower r l
      · rfl
      · have := disjoint r l v s; simp [ar.2, al.1] at this
    · cases s : slower l r
      · rfl
      · have := disjoint l r v s; simp [al.2, ar.1] at this

theorem any_pointR (x : VS) (r : RM) : anyR (pointR x) r = allowsR r x := by
  obtain ⟨lo, hi, il, ih, alt⟩ := r
  hs_keys (okeys lo ++ okeys hi ++ [x.key])
  cases lo <;> cases hi <;> cases il <;> cases ih <;>
    simp only [anyR, slower, pointR, allowsR, lowOK, highOK] <;> hs_rank <;> hs_omega

/-! ### `allows_all?/2` on pieces -/

open Classical in
/-- `a` allows every version `b` allows. -/
noncomputable def subB (a b : RM) : Bool := decide (SubR b a)

theorem subB_iff (a b : RM) : subB a b = true ↔ SubR b a := by
  simp [subB]

theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem two_versions (r : RM) (hc : CanonR r) (hk : r.ok) (w : VS) : ¬SubR r (pointR w) := by
  intro sub
  obtain ⟨v, v', hv, hv', lt, av, av'⟩ := two_of_canon r hc hk
  have e1 := sub v hv av
  have e2 := sub v' hv' av'
  rw [allows_point] at e1 e2
  simp only [beq_iff_eq] at e1 e2
  have e1' : vc v w = .eq := by rw [vc_swap, e1]; rfl
  rw [vc_eq_left e1', e2] at lt
  cases lt

theorem canon_lt (r : RM) (hc : CanonR r) (hk : r.ok) (m h : VS) (hm : r.lo = some m) (hh : r.hi = some h) :
    vc m h = .lt := by
  obtain ⟨v, v', hv, hv', lt, av, av'⟩ := two_of_canon r hc hk
  have l1 := low_le (allows_lo hm av)
  have l2 := high_le (allows_hi hh av')
  exact vc_le_lt l1 (vc_lt_le lt l2)

theorem sub_points (w x : VS) (hx : VOK x) : (vc w x == .eq) = subB (pointR w) (pointR x) := by
  apply bool_ext
  rw [subB_iff]
  constructor
  · intro h v _ av
    rw [allows_point] at av ⊢
    simp only [beq_iff_eq] at h av ⊢
    rw [vc_eq_left h, av]
  · intro h
    have := h x hx (by rw [allows_point, vc_refl]; rfl)
    rwa [allows_point] at this

open Elixir.HexSolver in
theorem all_ver_ver (D D' : Dispatcher) (hD : D.inner = some D') (w x : VS) (hx : VOK x) :
    Constraint.«allows_all?/2» D w.term x.term = .ok (boolT (subB (pointR w) (pointR x))) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  have e := ver_eq_ver w x
  rw [← sub_points w x hx]
  obtain ⟨w1, w2, w3, w4⟩ := w
  obtain ⟨x1, x2, x3, x4⟩ := x
  simp only [Constraint.«allows_all?/2», VS.term, ver] at e ⊢
  hs_maps
  simp [e]

open Elixir.HexSolver in
theorem all_ver_range (D D' : Dispatcher) (hD : D.inner = some D') (w : VS) (r : RM) (hc : CanonR r)
    (hk : r.ok) : Constraint.«allows_all?/2» D w.term r.term = .ok (boolT (subB (pointR w) r)) := by
  have sb : subB (pointR w) r = false := by
    cases h : subB (pointR w) r
    · rfl
    · exact absurd ((subB_iff _ _).mp h) (two_versions r hc hk w)
  rw [sb]
  have lt := canon_lt r hc hk
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  obtain ⟨lo, hi, il, ih, alt⟩ := r
  simp only at lt
  cases lo with
  | none =>
    obtain ⟨w1, w2, w3, w4⟩ := w
    simp only [Constraint.«allows_all?/2», VS.term, ver]
    hs_maps
    simp
  | some m =>
    cases hi with
    | none =>
      obtain ⟨w1, w2, w3, w4⟩ := w
      simp only [Constraint.«allows_all?/2», VS.term, ver]
      hs_maps
      simp
    | some h =>
      have mh := lt m h rfl rfl
      have e1 := ver_eq_ver w m
      have e2 := ver_eq_ver w h
      have nb : ((vc w m == .eq) && (vc w h == .eq)) = false := by
        cases e : vc w m
        · rfl
        · simp [vc_eq_left e, mh]
        · rfl
      obtain ⟨w1, w2, w3, w4⟩ := w
      obtain ⟨m1, m2, m3, m4⟩ := m
      obtain ⟨h1, h2, h3, h4⟩ := h
      simp only [Constraint.«allows_all?/2», VS.term, ver] at e1 e2 nb ⊢
      hs_maps
      cases il <;> cases ih <;> simp [e1, e2, nb]

open Elixir.HexSolver in
theorem all_range_ver (D D' : Dispatcher) (hD : D.inner = some D') (l : RM) (x : VS) (hx : VOK x) :
    Constraint.«allows_all?/2» D l.term x.term = .ok (boolT (subB l (pointR x))) := by
  have e : allowsR l x = subB l (pointR x) := by
    apply bool_ext
    rw [subB_iff]
    constructor
    · intro h v _ av
      rw [allows_point] at av
      simp only [beq_iff_eq] at av
      rwa [← allowsR_congr l x v av]
    · intro h
      exact h x hx (by rw [allows_point, vc_refl]; rfl)
  rw [← e]
  have a := allows_code D' l x
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  obtain ⟨x1, x2, x3, x4⟩ := x
  simp only [Constraint.«allows_all?/2», VS.term, ver] at a ⊢
  hs_maps
  simp [a]

open Elixir.HexSolver in
theorem all_range_range (D D' : Dispatcher) (hD : D.inner = some D') (l r : RM) (lc : goodR l) (rc : goodR r) :
    Constraint.«allows_all?/2» D l.term r.term = .ok (boolT (subB l r)) := by
  rw [allows_all_code D D' hD l r]
  congr 2
  apply bool_ext
  rw [subB_iff]
  exact sub_range l r lc.1 rc.1 lc.2 rc.2

open Elixir.HexSolver in
theorem all_piece_empty (D D' : Dispatcher) (hD : D.inner = some D') (p : CM) (hp : CanonP p) :
    Constraint.«allows_all?/2» D p.term CM.empty.term = .ok Term.true := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  cases p with
  | ver w =>
    obtain ⟨w1, w2, w3, w4⟩ := w
    simp only [Constraint.«allows_all?/2», VS.term, ver, CM.term]
    hs_maps
    simp
  | range l =>
    simp only [Constraint.«allows_all?/2», CM.term]
    hs_maps
    simp
  | _ => exact hp.elim

open Elixir.HexSolver in
/-- `allows_all?/2` on two pieces in canonical form. -/
theorem all_piece (D D' : Dispatcher) (hD : D.inner = some D') (p q : CM) (hp : CanonP p) (hq : CanonP q) :
    Constraint.«allows_all?/2» D p.term q.term = .ok (boolT (subB (toR p) (toR q))) := by
  cases p with
  | ver w =>
    cases q with
    | ver x => exact all_ver_ver D D' hD w x hq
    | range r => exact all_ver_range D D' hD w r hq.1 hq.2
    | _ => exact hq.elim
  | range l =>
    cases q with
    | ver x => exact all_range_ver D D' hD l x hq
    | range r => exact all_range_range D D' hD l r hp hq
    | _ => exact hq.elim
  | _ => exact hp.elim

/-! ### `allows_all?/2` on constraints -/

theorem pred_all {α : Type} (D : Dispatcher) (f : Term) (ta : α → Term) (P : α → Bool) :
    ∀ (ps : List α), (∀ p ∈ ps, D.pure f #[ta p] = .ok (boolT (P p))) →
      Elixir.Enum.«predicate_list/3» D (Term.list (ps.map ta)) (.atom "true") f = .ok (boolT (ps.all P))
  | [], _ => by simp [Elixir.Enum.«predicate_list/3»]
  | p :: ps, h => by
    have ih := pred_all D f ta P ps (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [Elixir.Enum.«predicate_list/3».eq_def]
    simp only [List.map_cons, h p List.mem_cons_self]
    cases hp : P p <;>
      simp [hp, Term.isMember, Erlang.erlang.«==/2», Erlang.erlang.«not/1»] at ih ⊢ <;>
      exact ih

theorem pred_any {α : Type} (D : Dispatcher) (f : Term) (ta : α → Term) (P : α → Bool) :
    ∀ (ps : List α), (∀ p ∈ ps, D.pure f #[ta p] = .ok (boolT (P p))) →
      Elixir.Enum.«predicate_list/3» D (Term.list (ps.map ta)) (.atom "false") f = .ok (boolT (ps.any P))
  | [], _ => by simp [Elixir.Enum.«predicate_list/3»]
  | p :: ps, h => by
    have ih := pred_any D f ta P ps (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [Elixir.Enum.«predicate_list/3».eq_def]
    simp only [List.map_cons, h p List.mem_cons_self]
    cases hp : P p <;>
      simp [hp, Term.isMember, Erlang.erlang.«==/2», Erlang.erlang.«not/1»] at ih ⊢ <;>
      exact ih

open Elixir.HexSolver in
/-- `allows_all?/2` on a version or a range and a union. -/
theorem all_union_right (n : Nat) (D : Dispatcher) (hD : D.inner = some (DT (n + 2))) (a : CM) (ha : CanonP a)
    (ps : List CM) (hps : ∀ p ∈ ps, CanonP p) :
    Constraint.«allows_all?/2» D a.term (unionL ps) = .ok (boolT (ps.all (fun p => subB (toR a) (toR p)))) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  cases a with
  | ver w =>
    have pa := pred_all (DT (n + 2)) (.function false "Elixir.HexSolver.Constraint" "-allows_all?/2-fun-0-" 1
      #[w.term]) CM.term (fun p => subB (toR (.ver w)) (toR p)) ps
      (fun p hp => all_piece (DT (n + 1)) (DT n) rfl (.ver w) p ha (hps p hp))
    obtain ⟨w1, w2, w3, w4⟩ := w
    simp only [Constraint.«allows_all?/2», VS.term, ver, unionL, CM.term] at pa ⊢
    hs_maps
    simp [Elixir.Enum.«all?/2», is_list_list]
    exact pa
  | range l =>
    have pa := pred_all (DT (n + 2)) (.function false "Elixir.HexSolver.Constraint" "-allows_all?/2-fun-1-" 1
      #[l.term]) CM.term (fun p => subB (toR (.range l)) (toR p)) ps
      (fun p hp => all_piece (DT (n + 1)) (DT n) rfl (.range l) p ha (hps p hp))
    simp only [Constraint.«allows_all?/2», unionL, CM.term] at pa ⊢
    hs_maps
    simp [Elixir.Enum.«all?/2», is_list_list]
    exact pa
  | _ => exact ha.elim

/-- `do_allows_all?/2`. -/
noncomputable def doAllB : List CM → List CM → Bool
  | p :: L, q :: R => if subB (toR p) (toR q) then doAllB (p :: L) R else doAllB L (q :: R)
  | _, [] => true
  | [], _ :: _ => false
termination_by L R => L.length + R.length

open Elixir.HexSolver in
theorem do_all_code : ∀ (k : Nat) (L R : List CM), L.length + R.length ≤ k → (∀ p ∈ L, CanonP p) →
    (∀ q ∈ R, CanonP q) → ∀ n (D : Dispatcher), D.inner = some (DT (n + k + 1)) →
    Constraint.«do_allows_all?/2» D (Term.list (L.map CM.term)) (Term.list (R.map CM.term)) =
      .ok (boolT (doAllB L R))
  | k, L, [], _, _, _, n, D, hD => by
    obtain ⟨_, _, _, inner, _, _⟩ := D
    simp only at hD
    subst hD
    rw [Constraint.«do_allows_all?/2».eq_def]
    cases L <;> simp [doAllB]
  | k, [], q :: R, _, _, _, n, D, hD => by
    obtain ⟨_, _, _, inner, _, _⟩ := D
    simp only at hD
    subst hD
    rw [Constraint.«do_allows_all?/2».eq_def]
    simp [doAllB]
  | 0, p :: L, q :: R, hk, _, _, _, _, _ => by simp at hk
  | k + 1, p :: L, q :: R, hk, hL, hR, n, D, hD => by
    simp only [List.length_cons] at hk
    have hp := hL p List.mem_cons_self
    have hq := hR q List.mem_cons_self
    have ap := all_piece (DT (n + k + 2)) (DT (n + k + 1)) (ofTable_inner _ _) p q hp hq
    obtain ⟨_, _, _, inner, _, _⟩ := D
    simp only at hD
    subst hD
    rw [Constraint.«do_allows_all?/2».eq_def]
    simp only [List.map_cons, show n + (k + 1) + 1 = n + k + 2 by omega, ap]
    rw [doAllB]
    cases subB (toR p) (toR q)
    · simp only [Term.isMember, boolT, Lynx.Except.guard_ok]
      simp
      exact do_all_code k L (q :: R) (by simp; omega) (fun x hx => hL x (List.mem_cons_of_mem _ hx)) hR n _
        (ofTable_inner _ _)
    · simp only [Term.isMember, boolT, Lynx.Except.guard_ok]
      simp
      exact do_all_code k (p :: L) R (by simp; omega) hL (fun x hx => hR x (List.mem_cons_of_mem _ hx)) n _
        (ofTable_inner _ _)

/-! ### Ordered pieces -/

theorem chain_pairwise : ∀ (xs : List RM), (∀ x ∈ xs, NonE x) → ChainR xs → xs.Pairwise GapR
  | [], _, _ => List.Pairwise.nil
  | [_], _, _ => List.pairwise_singleton _ _
  | x :: y :: rest, ne, ⟨g, ch⟩ => by
    have ih := chain_pairwise (y :: rest) (fun z hz => ne z (List.mem_cons_of_mem _ hz)) ch
    refine List.Pairwise.cons (fun z hz => ?_) ih
    rcases List.mem_cons.mp hz with rfl | hz
    · exact g
    · exact gap_trans g (ne y (by simp)) (List.rel_of_pairwise_cons ih hz)

theorem above_all : ∀ (xs : List RM) (g : VS), (∀ x ∈ xs, NonE x) → ChainR xs →
    (∀ y ∈ xs.head?, AboveR y g) → ∀ x ∈ xs, AboveR x g
  | [], _, _, _, _ => by simp
  | [y], _, _, _, h => by intro x hx; simp at hx; subst hx; exact h x rfl
  | y :: z :: rest, g, ne, ⟨gz, ch⟩, h => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h x rfl
    · exact above_all (z :: rest) g (fun w hw => ne w (List.mem_cons_of_mem _ hw)) ch
        (fun w hw => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
          subst hw
          exact above_next (h y rfl) (ne y List.mem_cons_self) gz) x hx

theorem allows_mid (q : RM) {a b c : VS} (ha : allowsR q a = true) (hb : allowsR q b = true)
    (ac : vc a c = .lt) (cb : vc c b = .lt) : allowsR q c = true := by
  simp only [allowsR, Bool.and_eq_true] at ha hb ⊢
  exact ⟨lowOK_mono ha.1 ac, highOK_mono hb.2 cb⟩

/-- A range within ordered ranges is within one of them. -/
theorem convex (q : RM) : ∀ (xs : List RM), (∀ x ∈ xs, NonE x) → ChainR xs → NonE q →
    (∀ v, VOK v → allowsR q v = true → ∃ x ∈ xs, allowsR x v = true) → ∃ x ∈ xs, SubR q x
  | [], _, _, ⟨w, hw, aw⟩, h => by obtain ⟨x, hx, -⟩ := h w hw aw; simp at hx
  | [x], _, _, _, h => ⟨x, List.mem_singleton_self x, fun v hv av => by
      obtain ⟨y, hy, ay⟩ := h v hv av
      simp at hy; subst hy; exact ay⟩
  | x :: y :: rest, ne, ⟨⟨g, hg, bl, ab⟩, ch⟩, ⟨w, hw, aw⟩, h => by
    have above := above_all (y :: rest) g (fun z hz => ne z (List.mem_cons_of_mem _ hz)) ch
      (fun z hz => by simp at hz; subst hz; exact ab)
    have ng : allowsR q g = false := by
      cases e : allowsR q g
      · rfl
      · obtain ⟨z, hz, az⟩ := h g hg e
        rcases List.mem_cons.mp hz with rfl | hz
        · have := bl g hg az; rw [vc_refl] at this; cases this
        · have := above z hz g hg az; rw [vc_refl] at this; cases this
    cases e : vc w g with
    | eq => rw [vs_eq hw.2.2.2 hg.2.2.2 e, ng] at aw; cases aw
    | lt =>
      refine ⟨x, List.mem_cons_self, fun v hv av => ?_⟩
      obtain ⟨z, hz, az⟩ := h v hv av
      rcases List.mem_cons.mp hz with rfl | hz
      · exact az
      · have gv := above z hz v hv az
        rw [allows_mid q aw av e gv] at ng; cases ng
    | gt =>
      obtain ⟨z, hz, sz⟩ := convex q (y :: rest) (fun z hz => ne z (List.mem_cons_of_mem _ hz)) ch ⟨w, hw, aw⟩
        (fun v hv av => by
          obtain ⟨z, hz, az⟩ := h v hv av
          rcases List.mem_cons.mp hz with rfl | hz
          · have vg := bl v hv az
            rw [allows_mid q av aw vg (vc_gt_lt e)] at ng; cases ng
          · exact ⟨z, hz, az⟩)
      exact ⟨z, List.mem_cons_of_mem _ hz, sz⟩

/-- What `do_allows_all?/2` decides on ordered pieces. -/
theorem doAll_sem : ∀ (k : Nat) (L R : List CM), L.length + R.length ≤ k → (∀ p ∈ L, CanonP p) →
    (∀ q ∈ R, CanonP q) → (L.map toR).Pairwise GapR → (R.map toR).Pairwise GapR →
    (doAllB L R = true ↔ ∀ q ∈ R, ∃ p ∈ L, SubR (toR q) (toR p))
  | k, L, [], _, _, _, _, _ => by cases L <;> simp [doAllB]
  | k, [], q :: R, _, _, _, _, _ => by
    simp only [doAllB, Bool.false_eq_true, false_iff]
    intro h
    obtain ⟨p, hp, -⟩ := h q List.mem_cons_self
    simp at hp
  | 0, p :: L, q :: R, hk, _, _, _, _ => by simp at hk
  | k + 1, p :: L, q :: R, hk, hL, hR, pL, pR => by
    simp only [List.length_cons] at hk
    have hL' : ∀ x ∈ L, CanonP x := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    have hR' : ∀ x ∈ R, CanonP x := fun x hx => hR x (List.mem_cons_of_mem _ hx)
    have pL' := (List.pairwise_cons.mp (List.map_cons ▸ pL)).2
    have pR' := (List.pairwise_cons.mp (List.map_cons ▸ pR)).2
    rw [doAllB]
    by_cases h : subB (toR p) (toR q) = true
    · simp only [h, ite_true]
      rw [doAll_sem k (p :: L) R (by simp; omega) hL hR' pL pR']
      constructor
      · intro all x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨p, List.mem_cons_self, (subB_iff _ _).mp h⟩
        · exact all x hx
      · intro all x hx
        exact all x (List.mem_cons_of_mem _ hx)
    · simp only [h, Bool.false_eq_true, ite_false]
      rw [doAll_sem k L (q :: R) (by simp; omega) hL' hR pL' pR]
      constructor
      · intro all x hx
        obtain ⟨y, hy, sy⟩ := all x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, sy⟩
      · intro all
        obtain ⟨p', hp', sp'⟩ := all q List.mem_cons_self
        have hp'' : p' ∈ L := by
          rcases List.mem_cons.mp hp' with rfl | hp'
          · exact absurd ((subB_iff _ _).mpr sp') h
          · exact hp'
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨p', hp'', sp'⟩
        obtain ⟨y, hy, sy⟩ := all x (List.mem_cons_of_mem _ hx)
        rcases List.mem_cons.mp hy with rfl | hy
        · -- `x` within `p` comes after `q` within a later piece
          exfalso
          obtain ⟨g, hg, bl, ab⟩ := List.rel_of_pairwise_cons (List.map_cons ▸ pL)
            (List.mem_map_of_mem (f := toR) hp'')
          obtain ⟨g2, -, bl2, ab2⟩ := List.rel_of_pairwise_cons (List.map_cons ▸ pR)
            (List.mem_map_of_mem (f := toR) hx)
          obtain ⟨w, hw, aw⟩ := canonP_nonE (hR q List.mem_cons_self)
          obtain ⟨u, hu, au⟩ := canonP_nonE (hR' x hx)
          have wu := vc_lt_trans' (bl2 w hw aw) (ab2 u hu au)
          have ug := bl u hu (sy u hu au)
          have gw := ab w hw (sp' w hw aw)
          exact vc_irrefl wu (by rw [vc_lt_trans' ug gw]; simp)
        · exact ⟨y, hy, sy⟩

/-! ### `allows_all?/2` on constraints -/

/-- The constraint is the empty one. -/
def isE : GM → Bool
  | .one .empty => true
  | _ => false

open Elixir.HexSolver in
theorem empty_code (g : GM) : Constraint.«empty?/1» g.term = .ok (boolT (isE g)) := by
  match g with
  | .one .empty => simp [Constraint.«empty?/1», Term.getMapKeys, isE]
  | .one (.ver w) =>
    obtain ⟨w1, w2, w3, w4⟩ := w
    simp only [Constraint.«empty?/1», GM.term, CM.term, VS.term, ver]
    hs_maps
    rfl
  | .one (.range r) =>
    simp only [Constraint.«empty?/1», GM.term, CM.term]
    hs_maps
    rfl
  | .one .any => simp [Constraint.«empty?/1», Term.getMapKeys, isE]
  | .union ps => simp [Constraint.«empty?/1», Term.getMapKeys, isE]

theorem validG_nonE (g : GM) (hg : ValidG g) (ne : isE g = false) : ∃ v, VOK v ∧ allowsG g v = true := by
  match g, hg with
  | .one .empty, _ => simp [isE] at ne
  | .one (.ver w), hw => exact ⟨w, hw, by simp [allowsG, allowsC, vc_refl]⟩
  | .one (.range r), hr =>
    obtain ⟨v, hv, av⟩ := canonP_nonE (c := .range r) hr
    exact ⟨v, hv, av⟩
  | .one .any, h => exact h.elim
  | .union ps, ⟨hl, oks, _⟩ =>
    match ps, hl, oks with
    | p :: _ :: _, _, oks =>
      obtain ⟨v, hv, av⟩ := canonP_nonE (pieceOK_canonP (oks p List.mem_cons_self))
      refine ⟨v, hv, ?_⟩
      rw [allows_toR' p (pieceOK_isPiece (oks p List.mem_cons_self))] at av
      simp [allowsG, anyC, av]

open Classical in
/-- `a` allows every version `b` allows. -/
noncomputable def semAll (a b : GM) : Bool := decide (∀ v, VOK v → allowsG b v = true → allowsG a v = true)

theorem semAll_iff (a b : GM) : semAll a b = true ↔ ∀ v, VOK v → allowsG b v = true → allowsG a v = true := by
  simp [semAll]

open Elixir.HexSolver in
theorem all_empty_code (D D' : Dispatcher) (hD : D.inner = some D') (t : Term) :
    Constraint.«allows_all?/2» D CM.empty.term t = Constraint.«empty?/1» t := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [Constraint.«allows_all?/2», CM.term]
  hs_maps

open Elixir.HexSolver in
theorem all_union_union_code (D D' : Dispatcher) (hD : D.inner = some D') (ps qs : List CM) :
    Constraint.«allows_all?/2» D (unionL ps) (unionL qs) =
      Constraint.«do_allows_all?/2» D' (Term.list (ps.map CM.term)) (Term.list (qs.map CM.term)) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [Constraint.«allows_all?/2», unionL]
  hs_maps
  rfl

open Elixir.HexSolver in
theorem all_union_one_code (D D' : Dispatcher) (hD : D.inner = some D') (ps : List CM) (c : CM)
    (hc : c.isEmpty = true ∨ isPiece c = true) :
    Constraint.«allows_all?/2» D (unionL ps) c.term =
      Constraint.«do_allows_all?/2» D' (Term.list (ps.map CM.term)) (Term.list [c.term]) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  cases c with
  | empty =>
    simp only [Constraint.«allows_all?/2», unionL, CM.term]
    hs_maps
    rfl
  | ver w =>
    obtain ⟨w1, w2, w3, w4⟩ := w
    simp only [Constraint.«allows_all?/2», unionL, CM.term, VS.term, ver]
    hs_maps
    rfl
  | range r =>
    simp only [Constraint.«allows_all?/2», unionL, CM.term]
    hs_maps
    rfl
  | any => simp [CM.isEmpty, isPiece] at hc

open Elixir.HexSolver in
theorem do_all_empty (D D' D'' : Dispatcher) (hD : D.inner = some D') (hD' : D'.inner = some D'') (p : CM)
    (hp : CanonP p) (ps : List CM) :
    Constraint.«do_allows_all?/2» D (Term.list ((p :: ps).map CM.term)) (Term.list [CM.empty.term]) =
      .ok Term.true := by
  have e := all_piece_empty D' D'' hD' p hp
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«do_allows_all?/2».eq_def]
  simp only [List.map_cons, e]
  simp [Term.isMember]
  obtain ⟨_, _, _, inner', _, _⟩ := D'
  simp only at hD'
  subst hD'
  rw [Constraint.«do_allows_all?/2».eq_def]
  cases ps <;> rfl

theorem allowsG_piece (c : CM) (hc : CanonP c) (v : VS) : allowsG (.one c) v = allowsR (toR c) v := by
  rw [allows_toR' c (canonP_isPiece hc)]; rfl

theorem all_one (c : CM) (hc : CanonP c) (b : GM) (hb : ValidG b) (n : Nat) :
    Elixir.HexSolver.Constraint.«allows_all?/2» (DT (n + 3)) (GM.one c).term b.term =
      .ok (boolT (semAll (.one c) b)) := by
  match b, hb with
  | .one .empty, _ =>
    rw [show semAll (.one c) (.one .empty) = true by simp [semAll_iff, allowsG, allowsC]]
    exact all_piece_empty (DT (n + 3)) (DT (n + 2)) rfl c hc
  | .one .any, h => exact h.elim
  | .one (.ver x), hx =>
    rw [show semAll (.one c) (.one (.ver x)) = subB (toR c) (toR (.ver x)) by
      apply bool_ext
      rw [semAll_iff, subB_iff]
      simp only [allowsG_piece c hc, allowsG_piece (.ver x) hx]
      rfl]
    exact all_piece (DT (n + 3)) (DT (n + 2)) rfl c (.ver x) hc hx
  | .one (.range r), hr =>
    rw [show semAll (.one c) (.one (.range r)) = subB (toR c) (toR (.range r)) by
      apply bool_ext
      rw [semAll_iff, subB_iff]
      simp only [allowsG_piece c hc, allowsG_piece (.range r) hr]
      rfl]
    exact all_piece (DT (n + 3)) (DT (n + 2)) rfl c (.range r) hc hr
  | .union qs, ⟨_, oks, _⟩ =>
    have cq : ∀ q ∈ qs, CanonP q := fun q hq => pieceOK_canonP (oks q hq)
    rw [show semAll (.one c) (.union qs) = qs.all (fun p => subB (toR c) (toR p)) by
      apply bool_ext
      rw [semAll_iff, List.all_eq_true]
      simp only [subB_iff, allowsG, anyC, List.any_eq_true]
      constructor
      · intro h q hq v hv av
        rw [← allowsG_piece c hc]
        exact h v hv ⟨q, hq, by rwa [← allows_toR' q (canonP_isPiece (cq q hq))]⟩
      · intro h v hv ⟨q, hq, aq⟩
        rw [← allows_toR' q (canonP_isPiece (cq q hq))] at aq
        have := h q hq v hv aq
        rwa [← allowsG_piece c hc] at this]
    exact all_union_right n (DT (n + 3)) rfl c hc qs cq

/-- Pieces of an ordered union within it are within one of its pieces. -/
theorem union_within (ps : List CM) (hp : UnionOK ps) (R : List CM) (hR : ∀ q ∈ R, CanonP q) :
    (∀ q ∈ R, ∃ p ∈ ps, SubR (toR q) (toR p)) ↔
      ∀ q ∈ R, ∀ v, VOK v → allowsC q v = true → anyC ps v = true := by
  obtain ⟨_, oks, chain⟩ := hp
  have cp : ∀ p ∈ ps, CanonP p := fun p h => pieceOK_canonP (oks p h)
  constructor
  · intro h q hq v hv av
    obtain ⟨p, hp, sp⟩ := h q hq
    rw [← allows_toR' q (canonP_isPiece (hR q hq))] at av
    have := sp v hv av
    rw [allows_toR' p (canonP_isPiece (cp p hp))] at this
    simp only [anyC, List.any_eq_true]
    exact ⟨p, hp, this⟩
  · intro h q hq
    have ne : ∀ x ∈ ps.map toR, NonE x := fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact canonP_nonE (cp p hp)
    obtain ⟨x, hx, sx⟩ := convex (toR q) (ps.map toR) ne (chainA_chainR ps cp chain) (canonP_nonE (hR q hq))
      (fun v hv av => by
        rw [allows_toR' q (canonP_isPiece (hR q hq))] at av
        have := h q hq v hv av
        simp only [anyC, List.any_eq_true] at this
        obtain ⟨p, hp, ap⟩ := this
        exact ⟨toR p, List.mem_map_of_mem hp, by rwa [allows_toR' p (canonP_isPiece (cp p hp))]⟩)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact ⟨p, hp, sx⟩

theorem union_pairwise (ps : List CM) (hp : UnionOK ps) : (ps.map toR).Pairwise GapR := by
  obtain ⟨_, oks, chain⟩ := hp
  have cp : ∀ p ∈ ps, CanonP p := fun p h => pieceOK_canonP (oks p h)
  exact chain_pairwise _ (fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact canonP_nonE (cp p hp)) (chainA_chainR ps cp chain)

theorem doAll_union (ps : List CM) (hp : UnionOK ps) (R : List CM) (hR : ∀ q ∈ R, CanonP q)
    (pR : (R.map toR).Pairwise GapR) :
    doAllB ps R = true ↔ ∀ q ∈ R, ∀ v, VOK v → allowsC q v = true → anyC ps v = true :=
  (doAll_sem _ ps R (Nat.le_refl _) (fun p h => pieceOK_canonP (hp.2.1 p h)) hR (union_pairwise ps hp) pR).trans
    (union_within ps hp R hR)

theorem all_union (ps : List CM) (hp : UnionOK ps) (b : GM) (hb : ValidG b) :
    ∃ K, ∀ n, Elixir.HexSolver.Constraint.«allows_all?/2» (DT (n + K)) (GM.union ps).term b.term =
      .ok (boolT (semAll (.union ps) b)) := by
  have cp : ∀ p ∈ ps, CanonP p := fun p h => pieceOK_canonP (hp.2.1 p h)
  match b, hb with
  | .one .empty, _ =>
    refine ⟨3, fun n => ?_⟩
    rw [show semAll (.union ps) (.one .empty) = true by simp [semAll_iff, allowsG, allowsC]]
    rw [GM.term, all_union_one_code (DT (n + 3)) (DT (n + 2)) rfl ps .empty (.inl rfl)]
    match ps, hp.1, cp with
    | p :: ps', _, cp => exact do_all_empty _ _ (DT n) rfl rfl p (cp p List.mem_cons_self) ps'
  | .one .any, h => exact h.elim
  | .one (.ver x), hx =>
    refine ⟨ps.length + 1 + 3, fun n => ?_⟩
    have one : ∀ q ∈ [CM.ver x], CanonP q := fun q hq => by simp at hq; subst hq; exact hx
    have dc := do_all_code (ps.length + 1) ps [.ver x] (by simp) cp one n (DT (n + (ps.length + 1) + 2))
      (ofTable_inner _ _)
    simp only [List.map_cons, List.map_nil] at dc
    rw [show n + (ps.length + 1 + 3) = (n + (ps.length + 1) + 2) + 1 by omega, GM.term,
      all_union_one_code _ _ (ofTable_inner _ _) ps (.ver x) (.inr rfl), dc]
    congr 2
    apply bool_ext
    rw [doAll_union ps hp [.ver x] one (by simp), semAll_iff]
    simp [allowsG]
  | .one (.range r), hr =>
    refine ⟨ps.length + 1 + 3, fun n => ?_⟩
    have one : ∀ q ∈ [CM.range r], CanonP q := fun q hq => by simp at hq; subst hq; exact hr
    have dc := do_all_code (ps.length + 1) ps [.range r] (by simp) cp one n (DT (n + (ps.length + 1) + 2))
      (ofTable_inner _ _)
    simp only [List.map_cons, List.map_nil] at dc
    rw [show n + (ps.length + 1 + 3) = (n + (ps.length + 1) + 2) + 1 by omega, GM.term,
      all_union_one_code _ _ (ofTable_inner _ _) ps (.range r) (.inr rfl), dc]
    congr 2
    apply bool_ext
    rw [doAll_union ps hp [.range r] one (by simp), semAll_iff]
    simp [allowsG]
  | .union qs, hq =>
    have cq : ∀ q ∈ qs, CanonP q := fun q h => pieceOK_canonP (hq.2.1 q h)
    refine ⟨ps.length + qs.length + 3, fun n => ?_⟩
    rw [show n + (ps.length + qs.length + 3) = (n + (ps.length + qs.length) + 2) + 1 by omega, GM.term, GM.term,
      all_union_union_code _ _ (ofTable_inner _ _) ps qs,
      do_all_code (ps.length + qs.length) ps qs (Nat.le_refl _) cp cq n (DT (n + (ps.length + qs.length) + 2))
        (ofTable_inner _ _)]
    congr 2
    apply bool_ext
    rw [doAll_union ps hp qs cq (union_pairwise qs hq), semAll_iff]
    simp only [allowsG, anyC, List.any_eq_true]
    constructor
    · intro h v hv ⟨q, hq, aq⟩
      exact h q hq v hv aq
    · intro h q hq v hv aq
      exact h v hv ⟨q, hq, aq⟩

/-- `allows_all?/2` on two constraints, from some call depth on. -/
theorem all_gm (a b : GM) (ha : ValidG a) (hb : ValidG b) :
    ∃ K, ∀ n, Elixir.HexSolver.Constraint.«allows_all?/2» (DT (n + K)) a.term b.term =
      .ok (boolT (semAll a b)) := by
  match a, ha with
  | .one .empty, _ =>
    refine ⟨1, fun n => ?_⟩
    rw [GM.term, all_empty_code (DT (n + 1)) (DT n) rfl, empty_code]
    congr 2
    apply bool_ext
    rw [semAll_iff]
    constructor
    · intro e v hv av
      cases b with
      | one c => cases c <;> simp [isE] at e; simp [allowsG, allowsC] at av
      | union ps => simp [isE] at e
    · intro h
      cases e : isE b
      · obtain ⟨v, hv, av⟩ := validG_nonE b hb e
        have := h v hv av
        simp [allowsG, allowsC] at this
      · rfl
  | .one .any, h => exact h.elim
  | .one (.ver w), hw => exact ⟨3, fun n => all_one (.ver w) hw b hb n⟩
  | .one (.range r), hr => exact ⟨3, fun n => all_one (.range r) hr b hb n⟩
  | .union ps, hp => exact all_union ps hp b hb

/-! ### `allows_any?/2` on constraints -/

open Classical in
/-- Some version is allowed by both. -/
noncomputable def semAny (a b : GM) : Bool := decide (∃ v, VOK v ∧ allowsG a v = true ∧ allowsG b v = true)

theorem semAny_iff (a b : GM) : semAny a b = true ↔ ∃ v, VOK v ∧ allowsG a v = true ∧ allowsG b v = true := by
  simp [semAny]

open Elixir.HexSolver in
theorem any_empty_code (D : Dispatcher) (t : Term) :
    Constraint.«allows_any?/2» D CM.empty.term t = Constraint.«empty?/1» t := by
  rw [Constraint.«allows_any?/2».eq_def]
  simp only [CM.term]
  hs_maps

open Elixir.HexSolver in
theorem any_ver_code (D : Dispatcher) (w : VS) (b : GM) (hb : isE b = false) :
    Constraint.«allows_any?/2» D w.term b.term = Constraint.«allows?/2» D b.term w.term := by
  obtain ⟨w1, w2, w3, w4⟩ := w
  rw [Constraint.«allows_any?/2».eq_def]
  match b with
  | .one .empty => simp [isE] at hb
  | .one (.ver x) =>
    obtain ⟨x1, x2, x3, x4⟩ := x
    simp only [GM.term, CM.term, VS.term, ver]
    hs_maps
    rfl
  | .one (.range r) =>
    obtain ⟨lo, hi, il, ih, alt⟩ := r
    cases alt <;> simp only [GM.term, CM.term, RM.term, RM.entries, RM.stdEntries, VS.term, ver,
      Bool.false_eq_true, ↓reduceIte] <;> hs_maps <;> rfl
  | .one .any =>
    simp only [GM.term, CM.term, VS.term, ver]
    hs_maps
    rfl
  | .union ps =>
    simp only [GM.term, unionL, VS.term, ver]
    hs_maps
    rfl

open Elixir.HexSolver in
theorem any_piece_empty_code (D : Dispatcher) (c : CM) (hc : isPiece c = true) :
    Constraint.«allows_any?/2» D c.term CM.empty.term = .ok Term.false := by
  rw [Constraint.«allows_any?/2».eq_def]
  cases c with
  | ver w =>
    obtain ⟨w1, w2, w3, w4⟩ := w
    simp only [CM.term, VS.term, ver]
    hs_maps
    rfl
  | range r =>
    simp only [CM.term]
    hs_maps
    rfl
  | _ => simp [isPiece] at hc

open Elixir.HexSolver in
theorem any_union_empty_code (D : Dispatcher) (ps : List CM) :
    Constraint.«allows_any?/2» D (unionL ps) CM.empty.term = .ok Term.false := by
  rw [Constraint.«allows_any?/2».eq_def]
  simp only [CM.term, unionL]
  hs_maps
  rfl

open Elixir.HexSolver in
theorem any_range_piece_code (D : Dispatcher) (l : RM) (c : CM) (hc : isPiece c = true) :
    Constraint.«allows_any?/2» D l.term c.term = .ok (boolT (anyR l (toR c))) := by
  cases c with
  | ver x =>
    have a := allows_code D l x
    rw [toR, anyR_comm, any_pointR]
    rw [Constraint.«allows_any?/2».eq_def]
    obtain ⟨x1, x2, x3, x4⟩ := x
    simp only [CM.term, VS.term, ver] at a ⊢
    hs_maps
    simp [a]
  | range r => exact allows_any_code D l r
  | _ => simp [isPiece] at hc

open Elixir.HexSolver in
theorem any_range_union_code (n : Nat) (l : RM) (qs : List CM) (hq : ∀ q ∈ qs, isPiece q = true) :
    Constraint.«allows_any?/2» (DT (n + 1)) l.term (unionL qs) = .ok (boolT (qs.any (fun q => anyR l (toR q)))) := by
  have pa := pred_any (DT (n + 1)) (.function false "Elixir.HexSolver.Constraint" "-allows_any?/2-fun-0-" 1
    #[l.term]) CM.term (fun q => anyR l (toR q)) qs (fun q hq' => any_range_piece_code (DT n) l q (hq q hq'))
  rw [Constraint.«allows_any?/2».eq_def]
  simp only [unionL]
  hs_maps
  simp [Elixir.Enum.«any?/2», is_list_list]
  exact pa

open Elixir.HexSolver in
theorem any_union_code (D : Dispatcher) (ps : List CM) (b : GM) (hb : isE b = false) :
    Constraint.«allows_any?/2» D (unionL ps) b.term =
      (do
        let x ← Constraint.«to_ranges/1» D (unionL ps)
        let y ← Constraint.«to_ranges/1» D b.term
        Constraint.«do_allows_any?/2» D x y) := by
  rw [Constraint.«allows_any?/2».eq_def]
  match b with
  | .one .empty => simp [isE] at hb
  | .one (.ver x) =>
    obtain ⟨x1, x2, x3, x4⟩ := x
    simp only [GM.term, CM.term, VS.term, ver, unionL]
    hs_maps
    rfl
  | .one (.range r) =>
    obtain ⟨lo, hi, il, ih, alt⟩ := r
    cases alt <;> simp only [GM.term, CM.term, RM.term, RM.entries, RM.stdEntries, unionL,
      Bool.false_eq_true, ↓reduceIte] <;> hs_maps <;> rfl
  | .one .any =>
    simp only [GM.term, CM.term, unionL]
    hs_maps
    rfl
  | .union qs =>
    simp only [GM.term, unionL]
    hs_maps
    rfl

/-- `do_allows_any?/2`. -/
def doAnyB : List RM → List RM → Bool
  | l :: L, r :: R => if anyR l r then true else if ahigher r l then doAnyB L (r :: R) else doAnyB (l :: L) R
  | _, _ => false
termination_by L R => L.length + R.length

open Elixir.HexSolver Elixir.HexSolver.Constraints in
theorem do_any_code (D : Dispatcher) : ∀ (k : Nat) (L R : List RM), L.length + R.length ≤ k →
    Constraint.«do_allows_any?/2» D (Term.list (L.map RM.term)) (Term.list (R.map RM.term)) =
      .ok (boolT (doAnyB L R))
  | k, [], R, _ => by
    rw [Constraint.«do_allows_any?/2».eq_def]
    cases R <;> simp [doAnyB]
  | k, l :: L, [], _ => by
    rw [Constraint.«do_allows_any?/2».eq_def]
    simp [doAnyB]
  | 0, l :: L, r :: R, hk => by simp at hk
  | k + 1, l :: L, r :: R, hk => by
    simp only [List.length_cons] at hk
    have e := allows_any_code D l r
    rw [show (!slower r l && !slower l r) = anyR l r from rfl] at e
    have ih1 := do_any_code D k (l :: L) R (by simp; omega)
    have ih2 := do_any_code D k L (r :: R) (by simp; omega)
    simp only [List.map_cons] at ih1 ih2
    rw [Constraint.«do_allows_any?/2».eq_def]
    simp only [List.map_cons, e, ahigher_code]
    rw [doAnyB]
    cases anyR l r
    · cases ahigher r l
      · simp [boolT, Erlang.erlang.«/=/2», ih1]
      · simp [boolT, Erlang.erlang.«/=/2», ih2]
    · simp [boolT, Erlang.erlang.«/=/2»]

/-- A range `to_ranges/1` makes of a piece. -/
def MeetOK (x : RM) : Prop := goodR x ∨ ∃ w, VOK w ∧ x = pointR w

theorem meetOK_nonE {x : RM} (h : MeetOK x) : NonE x := by
  rcases h with h | ⟨w, hw, rfl⟩
  · exact canonP_nonE (c := .range x) h
  · exact canonP_nonE (c := .ver w) hw

theorem any_point_meet (w : VS) (hw : VOK w) (r : RM) :
    allowsR r w = true ↔ ∃ v, VOK v ∧ allowsR (pointR w) v = true ∧ allowsR r v = true := by
  constructor
  · intro a
    exact ⟨w, hw, by rw [allows_point, vc_refl]; rfl, a⟩
  · intro ⟨v, _, av, ar⟩
    rw [allows_point] at av
    simp only [beq_iff_eq] at av
    rwa [allowsR_congr r w v av]

theorem any_meet (l r : RM) (hl : MeetOK l) (hr : MeetOK r) :
    anyR l r = true ↔ ∃ v, VOK v ∧ allowsR l v = true ∧ allowsR r v = true := by
  rcases hl with gl | ⟨w, hw, rfl⟩
  · rcases hr with gr | ⟨x, hx, rfl⟩
    · exact meet_range l r gl gr
    · rw [anyR_comm, any_pointR, any_point_meet x hx l]
      exact ⟨fun ⟨v, hv, a, b⟩ => ⟨v, hv, b, a⟩, fun ⟨v, hv, a, b⟩ => ⟨v, hv, b, a⟩⟩
  · rw [any_pointR, any_point_meet w hw r]

theorem high_up (l r : RM) (h : ahigher r l = true) (v : VS) (hv : highOK l.hi l.ih v = true) :
    highOK r.hi r.ih v = true := by
  obtain ⟨lo, hi, il, ih, a⟩ := l
  obtain ⟨lo', hi', il', ih', a'⟩ := r
  hs_keys (okeys hi ++ okeys hi' ++ [v.key])
  revert h hv
  cases hi <;> cases hi' <;> cases ih <;> cases ih' <;>
    (try simp only [ahigher, highOK]) <;> hs_rank <;> intro h hv <;> hs_omega

theorem below_higher (l r : RM) (nm : ¬∃ v, VOK v ∧ allowsR l v = true ∧ allowsR r v = true)
    (h : ahigher r l = true) (v : VS) (hv : VOK v) (av : allowsR l v = true) (w : VS) (hw : VOK w)
    (aw : allowsR r w = true) : vc v w = .lt := by
  simp only [allowsR, Bool.and_eq_true] at av aw
  cases e : vc v w with
  | lt => rfl
  | eq =>
    rw [vs_eq hv.2.2.2 hw.2.2.2 e] at av
    exact absurd ⟨w, hw, by simp [allowsR, av.1, av.2], by simp [allowsR, aw.1, aw.2]⟩ nm
  | gt =>
    exact absurd ⟨v, hv, by simp [allowsR, av.1, av.2],
      by simp [allowsR, lowOK_mono aw.1 (vc_gt_lt e), high_up l r h v av.2]⟩ nm

theorem below_lower (l r : RM) (nm : ¬∃ v, VOK v ∧ allowsR l v = true ∧ allowsR r v = true)
    (h : ahigher r l = false) (w : VS) (hw : VOK w) (aw : allowsR r w = true) (v : VS) (hv : VOK v)
    (av : allowsR l v = true) : vc w v = .lt := by
  simp only [allowsR, Bool.and_eq_true] at av aw
  cases e : vc w v with
  | lt => rfl
  | eq =>
    rw [vs_eq hw.2.2.2 hv.2.2.2 e] at aw
    exact absurd ⟨v, hv, by simp [allowsR, av.1, av.2], by simp [allowsR, aw.1, aw.2]⟩ nm
  | gt =>
    exact absurd ⟨w, hw, by simp [allowsR, lowOK_mono av.1 (vc_gt_lt e), high_sub l r w h aw.2],
      by simp [allowsR, aw.1, aw.2]⟩ nm

/-- What `do_allows_any?/2` decides on ordered ranges. -/
theorem doAny_sem : ∀ (k : Nat) (L R : List RM), L.length + R.length ≤ k → (∀ x ∈ L, MeetOK x) →
    (∀ x ∈ R, MeetOK x) → L.Pairwise GapR → R.Pairwise GapR →
    (doAnyB L R = true ↔ ∃ l ∈ L, ∃ r ∈ R, ∃ v, VOK v ∧ allowsR l v = true ∧ allowsR r v = true)
  | k, [], R, _, _, _, _, _ => by cases R <;> simp [doAnyB]
  | k, l :: L, [], _, _, _, _, _ => by simp [doAnyB]
  | 0, l :: L, r :: R, hk, _, _, _, _ => by simp at hk
  | k + 1, l :: L, r :: R, hk, hL, hR, pL, pR => by
    simp only [List.length_cons] at hk
    have ml := hL l List.mem_cons_self
    have mr := hR r List.mem_cons_self
    rw [doAnyB]
    cases a : anyR l r
    · have nm : ¬∃ v, VOK v ∧ allowsR l v = true ∧ allowsR r v = true := by
        intro h; rw [(any_meet l r ml mr).mpr h] at a; cases a
      cases h : ahigher r l
      · simp only [Bool.false_eq_true, ite_false]
        rw [doAny_sem k (l :: L) R (by simp; omega) hL (fun x hx => hR x (List.mem_cons_of_mem _ hx)) pL
          (List.pairwise_cons.mp pR).2]
        constructor
        · intro ⟨l', hl', r', hr', m⟩
          exact ⟨l', hl', r', List.mem_cons_of_mem _ hr', m⟩
        · intro ⟨l', hl', r', hr', v, hv, al, ar⟩
          rcases List.mem_cons.mp hr' with rfl | hr'
          · exfalso
            rcases List.mem_cons.mp hl' with rfl | hl'
            · exact nm ⟨v, hv, al, ar⟩
            · obtain ⟨u, hu, au⟩ := meetOK_nonE ml
              have vu := below_lower l r' nm h v hv ar u hu au
              obtain ⟨g, -, bl, ab⟩ := List.rel_of_pairwise_cons pL hl'
              have := vc_lt_trans' vu (vc_lt_trans' (bl u hu au) (ab v hv al))
              rw [vc_refl] at this; cases this
          · exact ⟨l', hl', r', hr', v, hv, al, ar⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [doAny_sem k L (r :: R) (by simp; omega) (fun x hx => hL x (List.mem_cons_of_mem _ hx)) hR
          (List.pairwise_cons.mp pL).2 pR]
        constructor
        · intro ⟨l', hl', r', hr', m⟩
          exact ⟨l', List.mem_cons_of_mem _ hl', r', hr', m⟩
        · intro ⟨l', hl', r', hr', v, hv, al, ar⟩
          rcases List.mem_cons.mp hl' with rfl | hl'
          · exfalso
            rcases List.mem_cons.mp hr' with rfl | hr'
            · exact nm ⟨v, hv, al, ar⟩
            · obtain ⟨w, hw, aw⟩ := meetOK_nonE mr
              have vw := below_higher l' r nm h v hv al w hw aw
              obtain ⟨g, -, bl, ab⟩ := List.rel_of_pairwise_cons pR hr'
              have := vc_lt_trans' vw (vc_lt_trans' (bl w hw aw) (ab v hv ar))
              rw [vc_refl] at this; cases this
          · exact ⟨l', hl', r', hr', v, hv, al, ar⟩
    · simp only [ite_true, true_iff]
      exact ⟨l, List.mem_cons_self, r, List.mem_cons_self, (any_meet l r ml mr).mp a⟩

theorem toRs_meetOK (g : GM) (hg : ValidG g) : ∀ x ∈ toRs g, MeetOK x := by
  match g, hg with
  | .one .empty, _ => simp [toRs]
  | .one (.ver w), hw => intro x hx; simp [toRs] at hx; subst hx; exact .inr ⟨w, hw, rfl⟩
  | .one (.range r), hr => intro x hx; simp [toRs] at hx; subst hx; exact .inl hr
  | .union ps, ⟨_, oks, _⟩ =>
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have := oks p hp
    cases p with
    | ver w => exact .inr ⟨w, this, rfl⟩
    | range r => exact .inl this.1
    | _ => exact this.elim

/-- `allows_any?/2` on two constraints that aren't both empty. -/
theorem any_gm (a b : GM) (ha : ValidG a) (hb : ValidG b) (ne : ¬(isE a = true ∧ isE b = true)) (n : Nat) :
    Elixir.HexSolver.Constraint.«allows_any?/2» (DT (n + 1)) a.term b.term = .ok (boolT (semAny a b)) := by
  have nb : isE b = true → semAny a b = false := by
    intro e
    cases b with
    | one c => cases c <;> simp [isE] at e; simp [semAny, allowsG, allowsC]
    | union ps => simp [isE] at e
  match a, ha with
  | .one .empty, _ =>
    have e : isE b = false := by simpa [isE] using ne
    rw [GM.term, any_empty_code, empty_code, e]
    congr 2
    symm
    simp [semAny, allowsG, allowsC]
  | .one .any, h => exact h.elim
  | .one (.ver w), hw =>
    cases e : isE b
    · rw [GM.term, any_ver_code _ w b e, allowsG_code n b w]
      congr 2
      apply bool_ext
      rw [semAny_iff]
      constructor
      · intro a
        exact ⟨w, hw, by simp [allowsG, allowsC, vc_refl], a⟩
      · intro ⟨v, _, av, bv⟩
        simp only [allowsG, allowsC, beq_iff_eq] at av
        rwa [allowsG_congr b w v av]
    · rw [nb e]
      cases b with
      | one c => cases c <;> simp [isE] at e; exact any_piece_empty_code _ (.ver w) rfl
      | union ps => simp [isE] at e
  | .one (.range l), hl =>
    match b, hb with
    | .one .empty, _ =>
      rw [nb rfl]
      exact any_piece_empty_code _ (.range l) rfl
    | .one .any, h => exact h.elim
    | .one (.ver x), hx =>
      rw [GM.term, GM.term, any_range_piece_code _ l (.ver x) rfl]
      congr 2
      apply bool_ext
      simp only [toR]
      rw [semAny_iff, any_meet l _ (.inl hl) (.inr ⟨x, hx, rfl⟩)]
      simp only [allowsG_piece (.range l) hl, allowsG_piece (.ver x) hx]
      rfl
    | .one (.range r), hr =>
      rw [GM.term, GM.term, any_range_piece_code _ l (.range r) rfl]
      congr 2
      apply bool_ext
      simp only [toR]
      rw [semAny_iff, any_meet l _ (.inl hl) (.inl hr)]
      simp only [allowsG_piece (.range l) hl, allowsG_piece (.range r) hr]
      rfl
    | .union qs, ⟨_, oks, _⟩ =>
      have cq : ∀ q ∈ qs, CanonP q := fun q h => pieceOK_canonP (oks q h)
      rw [GM.term, GM.term, any_range_union_code n l qs (fun q h => canonP_isPiece (cq q h))]
      congr 2
      apply bool_ext
      rw [semAny_iff, List.any_eq_true]
      constructor
      · intro ⟨q, hq, aq⟩
        have mq : MeetOK (toR q) := by
          have := oks q hq
          cases q with
          | ver x => exact .inr ⟨x, this, rfl⟩
          | range r => exact .inl this.1
          | _ => exact this.elim
        obtain ⟨v, hv, al, ar⟩ := (any_meet l _ (.inl hl) mq).mp aq
        refine ⟨v, hv, al, ?_⟩
        simp only [allowsG, anyC, List.any_eq_true]
        exact ⟨q, hq, by rwa [← allows_toR' q (canonP_isPiece (cq q hq))]⟩
      · intro ⟨v, hv, al, ar⟩
        simp only [allowsG, anyC, List.any_eq_true] at ar
        obtain ⟨q, hq, aq⟩ := ar
        have mq : MeetOK (toR q) := by
          have := oks q hq
          cases q with
          | ver x => exact .inr ⟨x, this, rfl⟩
          | range r => exact .inl this.1
          | _ => exact this.elim
        exact ⟨q, hq, (any_meet l _ (.inl hl) mq).mpr
          ⟨v, hv, al, by rwa [allows_toR' q (canonP_isPiece (cq q hq))]⟩⟩
  | .union ps, hp =>
    cases e : isE b
    · rw [GM.term, any_union_code _ ps b e]
      have t1 := to_ranges_code (n + 1) (.union ps) hp
      have t2 := to_ranges_code (n + 1) b hb
      simp only [GM.term] at t1
      simp only [t1, t2, bind, Except.bind]
      rw [do_any_code _ _ _ _ (Nat.le_refl _)]
      congr 2
      apply bool_ext
      rw [doAny_sem _ _ _ (Nat.le_refl _) (toRs_meetOK _ hp) (toRs_meetOK b hb)
        (chain_pairwise _ (toRs_ne _ hp) (toRs_chain _ hp)) (chain_pairwise _ (toRs_ne b hb) (toRs_chain b hb)),
        semAny_iff]
      have sa := (toRs_good _ hp).2.2
      have sb := (toRs_good b hb).2.2
      constructor
      · intro ⟨l, hl, r, hr, v, hv, al, ar⟩
        refine ⟨v, hv, ?_, ?_⟩
        · rw [← sa v]; simp only [allowsL, List.any_eq_true]; exact ⟨l, hl, al⟩
        · rw [← sb v]; simp only [allowsL, List.any_eq_true]; exact ⟨r, hr, ar⟩
      · intro ⟨v, hv, al, ar⟩
        rw [← sa v] at al
        rw [← sb v] at ar
        simp only [allowsL, List.any_eq_true] at al ar
        obtain ⟨l, hl, al⟩ := al
        obtain ⟨r, hr, ar⟩ := ar
        exact ⟨l, hl, r, hr, v, hv, al, ar⟩
    · rw [nb e]
      cases b with
      | one c => cases c <;> simp [isE] at e; exact any_union_empty_code _ ps
      | union qs => simp [isE] at e

/-! ### `witness/1` -/

/-- The smallest version of a piece. -/
def witC : CM → VS
  | .ver w => w
  | .range r => loWit r.lo r.il
  | _ => minV

/-- What `witness/1` returns. -/
def witG : GM → VS
  | .one c => witC c
  | .union (p :: _) => witC p
  | .union [] => minV

theorem next_code (m : VS) (hm : VOK m) : «next/1» m.term = .ok (nextV m).term := by
  obtain ⟨a, b, c, p⟩ := m
  obtain ⟨-, -, -, hp⟩ := hm
  simp only at hp
  obtain ⟨l, rfl⟩ := pre_list hp
  cases l with
  | nil =>
    simp only [«next/1», VS.term, ver, Term.list]
    hs_maps
    simp [nextV_nil]
  | cons x xs =>
    have := app_list (x :: xs) [.integer 0]
    simp only [«next/1», VS.term, ver] at this ⊢
    hs_maps
    simp only [this]
    rw [nextV_cons, ← Term.list_cons, snoc0_list]

theorem piece_witness_code (c : CM) (hc : AccOK c ∨ c = .empty) :
    «piece_witness/1» c.term = .ok (witC c).term := by
  cases c with
  | ver w =>
    obtain ⟨w1, w2, w3, w4⟩ := w
    simp only [«piece_witness/1», CM.term, VS.term, ver, witC]
    hs_maps
  | range r =>
    have rk : r.ok := by rcases hc with h | h; exact h; cases h
    obtain ⟨lo, hi, il, ih, alt⟩ := r
    cases lo with
    | none =>
      cases alt <;> simp only [«piece_witness/1», CM.term, RM.term, RM.entries, RM.stdEntries, bterm,
        Bool.false_eq_true, ↓reduceIte, witC, loWit] <;> hs_maps <;> rfl
    | some m =>
      have hm : VOK m := rk.1
      have nc := next_code m hm
      obtain ⟨m1, m2, m3, m4⟩ := m
      cases il <;> cases alt <;> simp only [«piece_witness/1», CM.term, RM.term, RM.entries, RM.stdEntries, bterm,
        Bool.false_eq_true, ↓reduceIte, witC, loWit, VS.term, ver] at nc ⊢ <;> hs_maps <;> first | exact nc | rfl
  | empty => simp [«piece_witness/1», Term.getMapKeys, witC]; rfl
  | any => simp [«piece_witness/1», Term.getMapKeys, witC]; rfl

theorem witness_code (g : GM) (hg : ValidO g) : «witness/1» g.term = .ok (witG g).term := by
  rcases hg with hg | rfl
  · match g, hg with
    | .one .empty, _ =>
      simp only [«witness/1», GM.term, CM.term]
      hs_maps
      exact piece_witness_code .empty (.inr rfl)
    | .one (.ver w), hw =>
      have := piece_witness_code (.ver w) (.inl hw)
      obtain ⟨w1, w2, w3, w4⟩ := w
      simp only [«witness/1», GM.term, CM.term, VS.term, ver] at this ⊢
      hs_maps
      exact this
    | .one (.range r), hr =>
      have := piece_witness_code (.range r) (.inl hr.2)
      obtain ⟨lo, hi, il, ih, alt⟩ := r
      cases alt <;> simp only [«witness/1», GM.term, CM.term, RM.term, RM.entries, RM.stdEntries,
        Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> hs_maps <;> exact this
    | .one .any, h => exact h.elim
    | .union ps, ⟨hl, oks, _⟩ =>
      match ps, hl, oks with
      | p :: q :: rest, _, oks =>
        have := piece_witness_code p (.inl (canonP_acc (pieceOK_canonP (oks p List.mem_cons_self))))
        simp only [«witness/1», GM.term, unionL, List.map_cons]
        hs_maps
        exact this
  · simp only [«witness/1», GM.term, CM.term]
    hs_maps
    exact piece_witness_code .any (.inl trivial)

theorem witC_mem (c : CM) (hc : CanonP c) : VOK (witC c) ∧ allowsC c (witC c) = true := by
  cases c with
  | ver w => exact ⟨hc, by simp [witC, allowsC, vc_refl]⟩
  | range r => exact ⟨loWit_ok r.lo r.il hc.2.1, loWit_mem r hc.1 hc.2⟩
  | _ => exact hc.elim

/-- `witness/1` returns a version a constraint allows when it allows any. -/
theorem witness_allows (g : GM) (hg : ValidO g) (ne : isE g = false) : VOK (witG g) ∧ allowsG g (witG g) = true := by
  rcases hg with hg | rfl
  · match g, hg with
    | .one .empty, _ => simp [isE] at ne
    | .one (.ver w), hw => exact witC_mem (.ver w) hw
    | .one (.range r), hr => exact witC_mem (.range r) hr
    | .one .any, h => exact h.elim
    | .union ps, ⟨hl, oks, _⟩ =>
      match ps, hl, oks with
      | p :: q :: rest, _, oks =>
        obtain ⟨hv, av⟩ := witC_mem p (pieceOK_canonP (oks p List.mem_cons_self))
        exact ⟨hv, by simp [witG, allowsG, anyC, av]⟩
  · exact ⟨minV_ok, rfl⟩

/-! ### The laws -/

theorem term_allows (g1 g2 : GM) (h : g1.term = g2.term) (v : VS) : allowsG g1 v = allowsG g2 v := by
  have h1 := allowsG_code 0 g1 v
  have h2 := allowsG_code 0 g2 v
  rw [h] at h1
  rw [h1] at h2
  exact boolT_inj (Except.ok.inj h2)

theorem isE_iff (g : GM) (hg : ValidO g) : isE g = true ↔ ∀ v, VOK v → allowsG g v = false := by
  constructor
  · intro e v _
    cases g with
    | one c => cases c <;> simp [isE] at e; rfl
    | union ps => simp [isE] at e
  · intro h
    cases e : isE g
    · exfalso
      rcases hg with hg | rfl
      · obtain ⟨v, hv, av⟩ := validG_nonE g hg e
        rw [h v hv] at av; cases av
      · have := h minV minV_ok; simp [allowsG, allowsC] at this
    · rfl

open Elixir.HexSolver in
/-- `difference/2` on two constraints: a valid constraint of the versions of the
first the second doesn't allow. -/
theorem diff_full (a b : GM) (ha : ValidG a) (hb : ValidG b) :
    ∃ K, ∀ n, ∃ g : GM, Constraint.«difference/2» (DT (n + K)) a.term b.term = .ok g.term ∧ ValidO g ∧
      ∀ v, VOK v → allowsG g v = (allowsG a v && !allowsG b v) := by
  obtain ⟨K1, h1⟩ := difference_gm a b ha hb
  obtain ⟨K2, h2⟩ := difference_valid_gm a b ha hb
  refine ⟨K1 + K2, fun n => ?_⟩
  obtain ⟨g1, c1, s1⟩ := h1 (n + K2)
  obtain ⟨g2, c2, v2⟩ := h2 (n + K1)
  rw [show n + K2 + K1 = n + (K1 + K2) by omega] at c1
  rw [show n + K1 + K2 = n + (K1 + K2) by omega] at c2
  rw [c1] at c2
  have e : g1.term = g2.term := Except.ok.inj c2
  exact ⟨g2, by rw [← e]; exact c1, v2, fun v hv => by rw [← term_allows g1 g2 e v, s1 v hv]⟩

open Elixir.HexSolver in
/-- `intersect/2` on two constraints: a valid constraint of the versions both allow. -/
theorem inter_full (a b : GM) (ha : ValidG a) (hb : ValidG b) :
    ∃ K, ∀ n, ∃ g : GM, Constraint.«intersect/2» (DT (n + K)) a.term b.term = .ok g.term ∧ ValidO g ∧
      ∀ v, VOK v → allowsG g v = (allowsG a v && allowsG b v) := by
  obtain ⟨K1, h1⟩ := intersect_gm a b ha hb
  obtain ⟨K2, h2⟩ := intersect_valid_gm a b ha hb
  refine ⟨K1 + K2, fun n => ?_⟩
  obtain ⟨g1, c1, s1⟩ := h1 (n + K2)
  obtain ⟨g2, c2, v2⟩ := h2 (n + K1)
  rw [show n + K2 + K1 = n + (K1 + K2) by omega] at c1
  rw [show n + K1 + K2 = n + (K1 + K2) by omega] at c2
  rw [c1] at c2
  have e : g1.term = g2.term := Except.ok.inj c2
  exact ⟨g2, by rw [← e]; exact c1, v2, fun v hv => by rw [← term_allows g1 g2 e v, s1 v hv]⟩

theorem isE_keys (g : GM) (e : isE g = false) :
    ∃ s, s ≠ "Elixir.HexSolver.Constraints.Empty" ∧ Term.getMapKeys [Term.atom "__struct__"] g.term = [.atom s] := by
  match g with
  | .one .empty => simp [isE] at e
  | .one (.ver w) =>
    refine ⟨"Elixir.Version", by decide, ?_⟩
    obtain ⟨w1, w2, w3, w4⟩ := w
    simp only [GM.term, CM.term, VS.term, ver]
    hs_maps
  | .one (.range r) =>
    refine ⟨"Elixir.HexSolver.Constraints.Range", by decide, ?_⟩
    obtain ⟨lo, hi, il, ih, alt⟩ := r
    cases alt <;> simp only [GM.term, CM.term, RM.term, RM.entries, RM.stdEntries, Bool.false_eq_true,
      ↓reduceIte] <;> hs_maps
  | .one .any => exact ⟨"Elixir.HexSolver.Constraints.Range", by decide, rfl⟩
  | .union ps => exact ⟨"Elixir.HexSolver.Constraints.Union", by decide, rfl⟩

theorem isE_one {g : GM} (e : isE g = true) : g = .one .empty := by
  match g with
  | .one .empty => rfl
  | .one (.ver _) | .one (.range _) | .one .any | .union _ => simp [isE] at e

/-- The difference of `b` and `a` is empty exactly when `a` allows every version `b` allows. -/
theorem semAll_isE (a b g : GM) (vg : ValidO g) (sg : ∀ v, VOK v → allowsG g v = (allowsG b v && !allowsG a v)) :
    semAll a b = isE g := by
  apply bool_ext
  rw [semAll_iff, isE_iff g vg]
  constructor
  · intro h v hv
    rw [sg v hv]
    cases e : allowsG b v
    · rfl
    · simp [h v hv e]
  · intro h v hv bv
    have := h v hv
    rw [sg v hv, bv] at this
    simpa using this

theorem allows_all_difference (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_all_difference:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_all_difference:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «allows_all_difference:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨K1, h1⟩ := all_gm a b va vb
  obtain ⟨K2, h2⟩ := diff_full b a vb va
  refine ⟨K1 + K2, fun depth hd => ?_⟩
  obtain ⟨g, hg, vg, sg⟩ := h2 (depth - K2)
  rw [show depth - K2 + K2 = depth by omega] at hg
  have ha' := h1 (depth - K1)
  rw [show depth - K1 + K1 = depth by omega] at ha'
  simp only [Lynx.apply_eq, «allows_all_difference:ensures/2», ha, hb, bind, Except.bind, hg, ha']
  rw [semAll_isE a b g vg sg]
  cases e : isE g
  · obtain ⟨s, hs, k⟩ := isE_keys g e
    rw [k]
    split
    · rename_i h; split at h <;> simp at h
    · rename_i v h
      split at h
      · rename_i heq; simp at heq; exact absurd heq hs
      · cases h; rfl
  · rw [isE_one e]
    simp [Term.getMapKeys]

theorem constraint_spec_e {D : Dispatcher} {t : Term} (h : «constraint?/1» D t = .ok Term.true) :
    ∃ g, «constraint/1» t = .ok g.term ∧ ValidG g ∧ (isE g = true → t = .atom "empty") := by
  have h0 := h
  rw [«constraint?/1».eq_def] at h
  split at h
  · exact ⟨.one .empty, rfl, trivial, fun _ => rfl⟩
  · obtain ⟨w, rfl, hw⟩ := version_ok h
    exact ⟨.one (.ver w), rfl, hw, fun e => by simp [isE] at e⟩
  · simp only [Term.«true», Except.andAlso_eq_true] at h
    obtain ⟨mn, mx, im, iM, l, -, built, good, -, -⟩ := range_good h.1 h.2
    exact ⟨.one (.range l), by simpa [«constraint/1»] using built, good, fun e => by simp [isE] at e⟩
  · obtain ⟨ps, hc, -, ok⟩ := union_spec h0
    exact ⟨.union ps, hc, ok, fun e => by simp [isE] at e⟩
  · simp at h

/-- The requirement that two constraints aren't both empty. -/
theorem not_both_empty {l r : Term} {a b : GM} (ha : isE a = true → l = .atom "empty")
    (hb : isE b = true → r = .atom "empty")
    (h : (do
      let x ← Erlang.erlang.«==/2» l (Term.atom "empty")
      (match x with
        | Term.atom "false" => pure (Term.atom "true")
        | Term.atom "true" => Erlang.erlang.«/=/2» r (Term.atom "empty")
        | y => Except.error (Exception.error (Term.tuple #[Term.atom "case_clause", y])) :
          Except Exception Term)) = .ok Term.true) :
    ¬(isE a = true ∧ isE b = true) := by
  intro ⟨ea, eb⟩
  rw [ha ea, hb eb] at h
  simp [Erlang.erlang.«==/2», Erlang.erlang.«/=/2»] at h

theorem semAny_isE (a b g : GM) (vg : ValidO g) (sg : ∀ v, VOK v → allowsG g v = (allowsG a v && allowsG b v)) :
    semAny a b = !isE g := by
  apply bool_ext
  rw [semAny_iff, Bool.not_eq_true', ← Bool.not_eq_true, isE_iff g vg]
  constructor
  · intro ⟨v, hv, av, bv⟩ h
    have := h v hv
    rw [sg v hv, av, bv] at this
    cases this
  · intro h
    cases e : isE g
    · obtain ⟨v, hv, gv⟩ : ∃ v, VOK v ∧ allowsG g v = true := by
        rcases vg with vg | rfl
        · exact validG_nonE g vg e
        · exact ⟨minV, minV_ok, rfl⟩
      rw [sg v hv, Bool.and_eq_true] at gv
      exact ⟨v, hv, gv.1, gv.2⟩
    · exact absurd ((isE_iff g vg).mp e) h

theorem allows_any_intersection (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_any_intersection:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_any_intersection:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «allows_any_intersection:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hne⟩ := requires
  obtain ⟨a, ha, va, ea⟩ := constraint_spec_e hl
  obtain ⟨b, hb, vb, eb⟩ := constraint_spec_e hr
  have ne := not_both_empty ea eb hne
  obtain ⟨K, h2⟩ := inter_full a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  obtain ⟨g, hg, vg, sg⟩ := h2 (depth - K)
  rw [show depth - K + K = depth by omega] at hg
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  have ha' := any_gm a b va vb ne m
  simp only [Lynx.apply_eq, «allows_any_intersection:ensures/2», ha, hb, bind, Except.bind, hg, ha']
  rw [semAny_isE a b g vg sg]
  cases e : isE g
  · obtain ⟨s, hs, k⟩ := isE_keys g e
    rw [k]
    split
    · rename_i h; split at h <;> simp at h
    · rename_i v h
      split at h
      · rename_i heq; simp at heq; exact absurd heq hs
      · cases h; rfl
  · rw [isE_one e]
    simp [Term.getMapKeys]

theorem allows_all_versions (left right version : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_all_versions:requires/3» Erlang.program.fun_table depth left right version =
        .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_all_versions:ensures/3» Erlang.program.fun_table depth left right version =
        .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «allows_all_versions:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hv⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨w, hw, wk⟩ := version_vs hv
  obtain ⟨K, h1⟩ := all_gm a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  have ha' := h1 (depth - K)
  rw [show depth - K + K = depth by omega] at ha'
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  have sem := (semAll_iff a b).mp
  simp only [Lynx.apply_eq, «allows_all_versions:ensures/3», ha, hb, hw, bind, Except.bind, ha', allowsG_code]
  cases e1 : semAll a b <;> cases e2 : allowsG b w <;> simp
  rw [sem e1 w wk e2]

theorem allows_any_versions (left right version : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_any_versions:requires/3» Erlang.program.fun_table depth left right version =
        .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_any_versions:ensures/3» Erlang.program.fun_table depth left right version =
        .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «allows_any_versions:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hv⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨w, hw, wk⟩ := version_vs hv
  refine from_depth_one fun m => ?_
  simp only [Lynx.apply_eq, «allows_any_versions:ensures/3», ha, hb, hw, bind, Except.bind, allowsG_code]
  cases e1 : allowsG a w <;> cases e2 : allowsG b w <;> simp
  have ne : ¬(isE a = true ∧ isE b = true) := by
    intro ⟨x, _⟩
    rw [isE_one x] at e1
    simp [allowsG, allowsC] at e1
  rw [any_gm a b va vb ne m, (semAny_iff a b).mpr ⟨w, wk, e1, e2⟩]

theorem allows_all_witness (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_all_witness:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_all_witness:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «allows_all_witness:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨K1, h1⟩ := all_gm a b va vb
  obtain ⟨K2, h2⟩ := diff_full b a vb va
  refine ⟨K1 + K2 + 1, fun depth hd => ?_⟩
  obtain ⟨g, hg, vg, sg⟩ := h2 (depth - K2)
  rw [show depth - K2 + K2 = depth by omega] at hg
  have ha' := h1 (depth - K1)
  rw [show depth - K1 + K1 = depth by omega] at ha'
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  simp only [Lynx.apply_eq, «allows_all_witness:ensures/2», ha, hb, bind, Except.bind, hg, ha',
    witness_code g vg, allowsG_code]
  cases e : semAll a b
  · have ne : isE g = false := by rw [← semAll_isE a b g vg sg, e]
    obtain ⟨wk, wg⟩ := witness_allows g vg ne
    rw [sg _ wk, Bool.and_eq_true] at wg
    simp [wg.1, wg.2]
  · rfl

theorem allows_any_witness (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_any_witness:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_any_witness:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «allows_any_witness:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hne⟩ := requires
  obtain ⟨a, ha, va, ea⟩ := constraint_spec_e hl
  obtain ⟨b, hb, vb, eb⟩ := constraint_spec_e hr
  have ne := not_both_empty ea eb hne
  obtain ⟨K, h2⟩ := inter_full a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  obtain ⟨g, hg, vg, sg⟩ := h2 (depth - K)
  rw [show depth - K + K = depth by omega] at hg
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  simp only [Lynx.apply_eq, «allows_any_witness:ensures/2», ha, hb, bind, Except.bind, hg,
    any_gm a b va vb ne m, witness_code g vg, allowsG_code]
  cases e : semAny a b
  · rfl
  · have ne' : isE g = false := by
      have := semAny_isE a b g vg sg
      rw [e] at this
      cases h : isE g
      · rfl
      · rw [h] at this; cases this
    obtain ⟨wk, wg⟩ := witness_allows g vg ne'
    rw [sg _ wk, Bool.and_eq_true] at wg
    simp [wg.1, wg.2]

/-! ### `empty?/1` and `any?/1` -/

theorem empty_witness (value : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «empty_witness:requires/1» Erlang.program.fun_table depth value = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «empty_witness:ensures/1» Erlang.program.fun_table depth value = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «empty_witness:requires/1»] at requires
  obtain ⟨a, ha, va⟩ := constraint_spec requires
  refine from_depth_one fun m => ?_
  simp only [Lynx.apply_eq, «empty_witness:ensures/1», ha, bind, Except.bind, empty_code,
    witness_code a (.inl va), allowsG_code]
  cases e : isE a
  · rw [(witness_allows a (.inl va) e).2]
    rfl
  · rfl

/-- `any?/1`. -/
def anyQ : GM → Bool
  | .one (.range r) => r.lo.isNone && r.hi.isNone
  | .one .any => true
  | _ => false

open Elixir.HexSolver in
theorem anyQ_code (g : GM) : Constraint.«any?/1» g.term = .ok (boolT (anyQ g)) := by
  match g with
  | .one .empty => rfl
  | .one (.ver w) =>
    obtain ⟨w1, w2, w3, w4⟩ := w
    simp only [Constraint.«any?/1», GM.term, CM.term, VS.term, ver]
    hs_maps
    rfl
  | .one (.range r) =>
    obtain ⟨lo, hi, il, ih, alt⟩ := r
    cases lo <;> cases hi <;> cases alt <;>
      simp only [Constraint.«any?/1», GM.term, CM.term, RM.term, RM.entries, RM.stdEntries, bterm,
        Bool.false_eq_true, ↓reduceIte] <;> hs_maps <;> rfl
  | .one .any => rfl
  | .union ps => rfl

/-- What `gap_after/1` returns on a piece with a maximum. -/
def gapA : CM → VS
  | .ver w => nextV w
  | .range r => match r.hi with
    | some h => if r.ih then nextV h else h
    | none => minV
  | _ => minV

/-- What `gap/1` returns. -/
def gapG : GM → VS
  | .union (p :: _) => gapA p
  | .one (.ver w) => nextV w
  | .one (.range r) => match r.lo with
    | none => gapA (.range r)
    | some m => if r.il then minV else m
  | _ => minV

theorem gap_after_code (c : CM) (hc : CanonP c) (hh : (toR c).hi.isSome = true) :
    «gap_after/1» c.term = .ok (gapA c).term := by
  cases c with
  | ver w =>
    have := next_code w hc
    obtain ⟨w1, w2, w3, w4⟩ := w
    simp only [«gap_after/1», CM.term, VS.term, ver, gapA] at this ⊢
    hs_maps
    exact this
  | range r =>
    obtain ⟨lo, hi, il, ih, alt⟩ := r
    simp only [toR] at hh
    cases hi with
    | none => simp at hh
    | some h =>
      have nc := next_code h hc.2.2
      obtain ⟨h1, h2, h3, h4⟩ := h
      cases ih <;> cases alt <;>
        simp only [«gap_after/1», CM.term, RM.term, RM.entries, RM.stdEntries, bterm, VS.term, ver, gapA,
          Bool.false_eq_true, ↓reduceIte] at nc ⊢ <;> hs_maps <;> first | exact nc | rfl
  | _ => exact hc.elim

theorem gap_code (g : GM) (hg : ValidG g) (na : anyQ g = false) : «gap/1» g.term = .ok (gapG g).term := by
  match g, hg with
  | .one .empty, _ => rfl
  | .one (.ver w), hw =>
    have := next_code w hw
    obtain ⟨w1, w2, w3, w4⟩ := w
    simp only [«gap/1», GM.term, CM.term, VS.term, ver, gapG] at this ⊢
    hs_maps
    exact this
  | .one (.range r), hr =>
    obtain ⟨lo, hi, il, ih, alt⟩ := r
    cases lo with
    | none =>
      have ga := gap_after_code (.range ⟨none, hi, il, ih, alt⟩) hr (by
        cases hi <;> simp_all [anyQ, toR])
      cases alt <;> simp only [«gap/1», GM.term, CM.term, RM.term, RM.entries, RM.stdEntries, bterm,
        Bool.false_eq_true, ↓reduceIte, gapG] at ga ⊢ <;> hs_maps <;> exact ga
    | some m =>
      obtain ⟨m1, m2, m3, m4⟩ := m
      cases il <;> cases alt <;> simp only [«gap/1», GM.term, CM.term, RM.term, RM.entries, RM.stdEntries, bterm,
        VS.term, ver, Bool.false_eq_true, ↓reduceIte, gapG] <;> hs_maps <;> rfl
  | .one .any, h => exact h.elim
  | .union ps, ⟨hl, oks, chain⟩ =>
    match ps, hl, oks, chain with
    | p :: q :: rest, _, oks, ⟨a, _⟩ =>
      have cp := pieceOK_canonP (oks p List.mem_cons_self)
      have cq := pieceOK_canonP (oks q (by simp))
      obtain ⟨gg, hgg, bl, -⟩ := (apart_gap p q cp cq).mp a
      obtain ⟨h, eh, -⟩ := canon_hi cp hgg bl
      have := gap_after_code p cp (by simp [eh])
      simp only [«gap/1», GM.term, unionL, List.map_cons, gapG]
      hs_maps
      exact this

/-- `gap/1` returns a version a constraint doesn't allow when there is one. -/
theorem gap_out (g : GM) (hg : ValidG g) (na : anyQ g = false) : allowsG g (gapG g) = false := by
  match g, hg with
  | .one .empty, _ => rfl
  | .one (.ver w), hw =>
    simp only [allowsG, allowsC, gapG]
    rw [next_lt w hw.2.2.2]
    rfl
  | .one (.range r), hr =>
    obtain ⟨lo, hi, il, ih, alt⟩ := r
    simp only [allowsG, allowsC, gapG]
    cases lo with
    | none =>
      cases hi with
      | none => simp [anyQ] at na
      | some h =>
        have hh : VOK h := hr.2.2
        simp only [gapA, allowsR, highOK]
        cases ih
        · simp [vc_refl]
        · simp [vc_lt_gt (next_lt h hh.2.2.2)]
    | some m =>
      simp only [allowsR, lowOK]
      cases il
      · simp [vc_refl]
      · have nm := (canonLo_incl hr.1.1).1
        simp [vc_lt_gt (minV_lt hr.2.1 nm)]
  | .one .any, h => exact h.elim
  | .union ps, ⟨hl, oks, chain⟩ =>
    match ps, hl, oks, chain with
    | p :: q :: rest, _, oks, ⟨a, ch⟩ =>
      have cp := pieceOK_canonP (oks p List.mem_cons_self)
      have cq := pieceOK_canonP (oks q (by simp))
      obtain ⟨gg, hgg, bl, ab⟩ := (apart_gap p q cp cq).mp a
      obtain ⟨h, eh, hg, hi⟩ := canon_hi cp hgg bl
      have hk : VOK h := by have := (canonP_ok cp).2; rw [eh] at this; exact this
      -- the version is above `p` and at most the version between `p` and `q`
      have out : allowsR (toR p) (gapA p) = false ∧ vc (gapA p) gg ≠ .gt := by
        cases p with
        | ver x =>
          simp only [toR, pointR] at eh
          cases eh
          refine ⟨by simp only [toR, gapA]; rw [allows_point, next_lt h hk.2.2.2]; rfl,
            next_least h gg hk.2.2.2 hgg.2.2.2 (hi rfl)⟩
        | range r =>
          simp only [toR] at eh hi
          simp only [toR, gapA, eh, allowsR, highOK]
          cases e : r.ih
          · simp [vc_refl, hg]
          · simp [vc_lt_gt (next_lt h hk.2.2.2), next_least h gg hk.2.2.2 hgg.2.2.2 (hi e)]
        | _ => exact cp.elim
      have later := above_all ((q :: rest).map toR) gg (fun x hx => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
          exact canonP_nonE (pieceOK_canonP (oks c (List.mem_cons_of_mem _ hc))))
        (chainA_chainR (q :: rest) (fun c hc => pieceOK_canonP (oks c (List.mem_cons_of_mem _ hc))) ch)
        (fun y hy => by simp at hy; subst hy; exact ab)
      have gk : VOK (gapA p) := by
        cases p with
        | ver x => exact nextV_ok cp
        | range r =>
          simp only [toR] at eh
          simp only [gapA, eh]
          split
          · exact nextV_ok hk
          · exact hk
        | _ => exact cp.elim
      show anyC (p :: q :: rest) (gapA p) = false
      rw [anyC_cons, Bool.or_eq_false_iff]
      refine ⟨by rw [← allows_toR' p (canonP_isPiece cp)]; exact out.1, ?_⟩
      apply List.any_eq_false.mpr
      intro c hc ac
      have cc := pieceOK_canonP (oks c (List.mem_cons_of_mem _ hc))
      have := later (toR c) (List.mem_map_of_mem hc) (gapA p) gk
        (by rwa [allows_toR' c (canonP_isPiece cc)])
      exact out.2 (vc_lt_gt this)

theorem any_gap (value : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «any_gap:requires/1» Erlang.program.fun_table depth value = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «any_gap:ensures/1» Erlang.program.fun_table depth value = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «any_gap:requires/1»] at requires
  obtain ⟨a, ha, va⟩ := constraint_spec requires
  refine from_depth_one fun m => ?_
  simp only [Lynx.apply_eq, «any_gap:ensures/1», ha, bind, Except.bind, anyQ_code]
  cases e : anyQ a
  · simp only [gap_code a va e, allowsG_code, gap_out a va e]
    rfl
  · rfl

end HexSolverLaws
