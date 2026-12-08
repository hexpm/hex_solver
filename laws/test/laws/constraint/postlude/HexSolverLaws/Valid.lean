module

public import Lynx
public import HexSolverLaws.Unite

@[expose] public section

open Lynx

/-!
The constraints `valid?/1` accepts, and the order of the pieces of a union.
Two pieces of a valid union have a version between them that is in neither.
`GapR` states that of the versions two ranges allow, so it holds for any part
of the ranges and for normalized ranges, and `apart_gap` shows it is what
`apart?/2` decides on pieces in the canonical form of `Range.normalize/1`.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

/-- A constraint `valid?/1` accepts: one `constraint?/1` accepts, or the range of
any version. -/
def ValidO (g : GM) : Prop := ValidG g ∨ g = .one .any

/-! ### `valid?/1` -/

theorem valid_range_code (D : Dispatcher) (r : RM) (rk : r.ok) :
    «valid_range?/1» D r.term = .ok (boolT (ceq (normR r) (.range r))) := by
  simp only [«valid_range?/1», normalize_code D r rk.1 rk.2, bind, Except.bind]
  exact ceq_code (normR r) (.range r)

theorem valid_canon_code (D : Dispatcher) (r : RM) (h : goodR r) : «valid_range?/1» D r.term = .ok Term.true := by
  rw [valid_range_code D r h.2, (canon_ceq r h.2).mpr h.1]
  rfl

theorem valid_piece_code (D : Dispatcher) (c : CM) (h : PieceOK c) : «valid_piece?/1» D c.term = .ok Term.true := by
  cases c with
  | ver w => simp [«valid_piece?/1», Term.getMapKeys]
  | range r =>
    obtain ⟨g, b⟩ := h
    have v := valid_canon_code D r g
    obtain ⟨lo, hi, il, ih, alt⟩ := r
    simp only [«valid_piece?/1»]
    hs_maps
    rw [v]
    cases lo <;> cases hi <;> simp at b <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> rfl
  | empty => exact h.elim
  | any => exact h.elim

theorem valid_pieces_code (D : Dispatcher) : ∀ (ps : List CM), ps ≠ [] → (∀ p ∈ ps, PieceOK p) → ChainA ps →
    «valid_pieces?/1» D (Term.list (ps.map CM.term)) = .ok Term.true
  | [], h, _, _ => absurd rfl h
  | [p], _, oks, _ => by
    simp only [List.map_cons, List.map_nil, Term.list, «valid_pieces?/1»]
    exact valid_piece_code D p (oks p List.mem_cons_self)
  | p :: q :: rest, _, oks, ⟨⟨s, a⟩, chain⟩ => by
    have op := oks p List.mem_cons_self
    have oq := oks q (by simp)
    have tail := valid_pieces_code D (q :: rest) (by simp) (fun x hx => oks x (List.mem_cons_of_mem _ hx)) chain
    simp only [List.map_cons] at tail ⊢
    rw [«valid_pieces?/1».eq_def]
    simp only [Term.list] at tail ⊢
    rw [valid_piece_code D p op, tail, apart_code D p q op oq, s, a]
    rfl

theorem valid_ok (D : Dispatcher) (g : GM) (h : ValidO g) : «valid?/1» D g.term = .ok Term.true := by
  rcases h with h | rfl
  · cases g with
    | one c =>
      cases c with
      | empty => simp [«valid?/1», Term.getMapKeys]
      | ver w => simp [«valid?/1», Term.getMapKeys]
      | range r =>
        have v := valid_canon_code D r h
        simpa [«valid?/1», Term.getMapKeys] using v
      | any => exact h.elim
    | union ps =>
      obtain ⟨hl, oks, chain⟩ := h
      match ps, hl, oks, chain with
      | p :: q :: rest, _, oks, chain =>
        have := valid_pieces_code D (p :: q :: rest) (by simp) oks chain
        simpa [«valid?/1», Term.getMapKeys] using this
  · have v : «valid_range?/1» D CM.any.term = .ok Term.true := by
      simp only [«valid_range?/1», normalize_any_code D, bind, Except.bind]
      rfl
    simpa [«valid?/1», Term.getMapKeys] using v

/-! ### Gaps between ranges -/

/-- Every version `r` allows is below `g`. -/
def BelowR (r : RM) (g : VS) : Prop := ∀ v, VOK v → allowsR r v = true → vc v g = .lt

/-- Every version `r` allows is above `g`. -/
def AboveR (r : RM) (g : VS) : Prop := ∀ v, VOK v → allowsR r v = true → vc g v = .lt

/-- Some version is above every version `a` allows and below every version `b` allows. -/
def GapR (a b : RM) : Prop := ∃ g, VOK g ∧ BelowR a g ∧ AboveR b g

/-- The range allows some version. -/
def NonE (r : RM) : Prop := ∃ v, VOK v ∧ allowsR r v = true

/-- Every version `a` allows, `b` allows. -/
def SubR (a b : RM) : Prop := ∀ v, VOK v → allowsR a v = true → allowsR b v = true

theorem gap_mono {a b a' b' : RM} (h : GapR a b) (ha : SubR a' a) (hb : SubR b' b) : GapR a' b' := by
  obtain ⟨g, hg, bl, ab⟩ := h
  exact ⟨g, hg, fun v hv av => bl v hv (ha v hv av), fun v hv av => ab v hv (hb v hv av)⟩

theorem above_next {r s : RM} {g : VS} (h : AboveR r g) (hr : NonE r) (h2 : GapR r s) : AboveR s g := by
  obtain ⟨w, hw, aw⟩ := hr
  obtain ⟨g2, -, bl, ab⟩ := h2
  exact fun v hv av => vc_lt_trans' (h w hw aw) (vc_lt_trans' (bl w hw aw) (ab v hv av))

theorem gap_trans {a b c : RM} (h1 : GapR a b) (hb : NonE b) (h2 : GapR b c) : GapR a c := by
  obtain ⟨g, hg, bl, ab⟩ := h1
  exact ⟨g, hg, bl, above_next ab hb h2⟩

theorem high_le {h v : VS} {i : Bool} (a : highOK (some h) i v = true) : vc v h ≠ .gt := by
  simp only [highOK] at a; revert a; cases vc v h <;> simp

theorem high_lt {h v : VS} (a : highOK (some h) false v = true) : vc v h = .lt := by
  simp only [highOK] at a; revert a; cases vc v h <;> simp

theorem low_le {m v : VS} {i : Bool} (a : lowOK (some m) i v = true) : vc m v ≠ .gt := by
  simp only [lowOK] at a; revert a; cases vc m v <;> simp

theorem low_lt {m v : VS} (a : lowOK (some m) false v = true) : vc m v = .lt := by
  simp only [lowOK] at a; revert a; cases vc m v <;> simp

theorem allows_hi {r : RM} {h v : VS} (e : r.hi = some h) (a : allowsR r v = true) :
    highOK (some h) r.ih v = true := by
  simp only [allowsR, Bool.and_eq_true] at a; rw [← e]; exact a.2

theorem allows_lo {r : RM} {m v : VS} (e : r.lo = some m) (a : allowsR r v = true) :
    lowOK (some m) r.il v = true := by
  simp only [allowsR, Bool.and_eq_true] at a; rw [← e]; exact a.1

/-- Two ranges, the first strictly lower than the second and not adjacent to
it, have a version between them. -/
theorem apart_gapR (a b : RM) (ha : a.ok) (hb : b.ok) (s : slower a b = true) (n : adjR a b = false) : GapR a b := by
  obtain ⟨alo, ahi, ail, aih, aalt⟩ := a
  obtain ⟨blo, bhi, bil, bih, balt⟩ := b
  cases ahi with
  | none => simp [slower] at s
  | some h =>
  cases blo with
  | none => simp [slower] at s
  | some l =>
  have hh : VOK h := ha.2
  have hl : VOK l := hb.1
  simp only [slower] at s
  simp only [adjR, succE, oeqB, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at n
  have below : ∀ v, VOK v → allowsR ⟨alo, some h, ail, aih, aalt⟩ v = true → vc v h ≠ .gt :=
    fun v _ av => high_le (allows_hi rfl av)
  have above : ∀ w, VOK w → allowsR ⟨some l, bhi, bil, bih, balt⟩ w = true → vc l w ≠ .gt :=
    fun w _ aw => low_le (allows_lo rfl aw)
  cases e : vc h l with
  | gt => rw [e] at s; cases s
  | lt =>
    cases aih
    · exact ⟨h, hh, fun v _ av => high_lt (allows_hi rfl av), fun w hw aw => vc_lt_le e (above w hw aw)⟩
    cases bil
    · exact ⟨l, hl, fun v hv av => vc_le_lt (below v hv av) e, fun w _ aw => low_lt (allows_lo rfl aw)⟩
    have np : predEq l h = false := by
      rcases n.2 with n | n
      · simp at n
      · simpa using n
    have nl : vc (nextV h) l = .lt := by
      apply lt_of_le_ne (nextV_ok hh).2.2.2 hl.2.2.2 (next_least h l hh.2.2.2 hl.2.2.2 e)
      intro eq
      have := (predEq_iff hh hl).mpr eq
      rw [np] at this; cases this
    exact ⟨nextV h, nextV_ok hh, fun v hv av => vc_le_lt (below v hv av) (next_lt h hh.2.2.2),
      fun w hw aw => vc_lt_le nl (above w hw aw)⟩
  | eq =>
    rw [e] at s
    have both : aih = false ∧ bil = false := by
      have n1 := n.1
      simp only [e, beq_self_eq_true, Bool.true_eq_false, false_or] at n1
      revert s n1; cases aih <;> cases bil <;> simp
    obtain ⟨rfl, rfl⟩ := both
    refine ⟨h, hh, fun v _ av => high_lt (allows_hi rfl av), fun w _ aw => ?_⟩
    rw [vc_eq_left e]; exact low_lt (allows_lo rfl aw)

/-- A version at or above the minimum of a range above `g` is above `g`. -/
theorem above_low (r : RM) (g : VS) (hg : VOK g) (rk : r.ok) (ab : AboveR r g) (ne : NonE r) (v : VS) (hv : VOK v)
    (hl : lowOK r.lo r.il v = true) : vc g v = .lt := by
  obtain ⟨w, hw, aw⟩ := ne
  have hw' : highOK r.hi r.ih w = true := by simp only [allowsR, Bool.and_eq_true] at aw; exact aw.2
  have lw : lowOK r.lo r.il w = true := by simp only [allowsR, Bool.and_eq_true] at aw; exact aw.1
  have mem : ∀ u, lowOK r.lo r.il u = true → vc u w ≠ .gt → allowsR r u = true := by
    intro u lu uw
    simp only [allowsR, lu, Bool.true_and]
    cases e : vc u w
    · exact highOK_mono hw' e
    · rw [highOK_congr _ _ e]; exact hw'
    · exact absurd e uw
  cases hlo : r.lo with
  | none =>
    have := ab minV minV_ok (mem minV (by rw [hlo]; rfl) (min_least w hw))
    have := vc_le_lt (min_least g hg) this
    rw [vc_refl] at this; cases this
  | some m =>
    have hm : VOK m := by have := rk.1; rw [hlo] at this; exact this
    rw [hlo] at hl lw
    cases il : r.il
    · rw [il] at hl lw
      have mw := low_lt lw
      have nm := ab (nextV m) (nextV_ok hm) (mem (nextV m) (by rw [hlo, il]; simp [lowOK, next_lt m hm.2.2.2])
        (next_least m w hm.2.2.2 hw.2.2.2 mw))
      exact vc_lt_le nm (next_least m v hm.2.2.2 hv.2.2.2 (low_lt hl))
    · rw [il] at hl lw
      have gm := ab m hm (mem m (by rw [hlo, il]; simp [lowOK, vc_refl]) (low_le lw))
      exact vc_lt_le gm (low_le hl)

/-! ### Pieces in canonical form -/

theorem canonP_ok {c : CM} (h : CanonP c) : (toR c).ok := by
  cases c with
  | ver x => exact ⟨h, h⟩
  | range y => exact h.2
  | _ => exact h.elim

theorem canonP_nonE {c : CM} (h : CanonP c) : NonE (toR c) := by
  cases c with
  | ver x => exact ⟨x, h, by simp [toR, allows_point, vc_refl]⟩
  | range y =>
    obtain ⟨v, -, hv, -, -, av, -⟩ := two_of_canon y h.1 h.2
    exact ⟨v, hv, av⟩
  | _ => exact h.elim

theorem pieceOK_canonP {c : CM} (h : PieceOK c) : CanonP c := by
  cases c with
  | ver x => exact h
  | range y => exact h.1
  | _ => exact h.elim

theorem canonP_validG {c : CM} (h : CanonP c) : ValidG (.one c) := by
  cases c with
  | ver x => exact h
  | range y => exact h
  | _ => exact h.elim

theorem canon_hi {c : CM} (h : CanonP c) {g : VS} (hg : VOK g) (bl : BelowR (toR c) g) :
    ∃ x, (toR c).hi = some x ∧ vc x g ≠ .gt ∧ ((toR c).ih = true → vc x g = .lt) := by
  cases c with
  | ver x =>
    have := bl x h (by simp [toR, allows_point, vc_refl])
    exact ⟨x, rfl, by simp [this], fun _ => this⟩
  | range y => exact canon_hi_le y h.1 h.2 g hg bl
  | _ => exact h.elim

theorem canon_lo {c : CM} (h : CanonP c) {g : VS} (hg : VOK g) (ab : AboveR (toR c) g) :
    ∃ m, (toR c).lo = some m ∧ vc g m ≠ .gt ∧ ((toR c).il = true → vc g m = .lt) := by
  cases c with
  | ver x =>
    have := ab x h (by simp [toR, allows_point, vc_refl])
    exact ⟨x, rfl, by simp [this], fun _ => this⟩
  | range y => exact canon_lo_ge y h.1 h.2 g hg ab
  | _ => exact h.elim

/-- `apart?/2` on two pieces in canonical form decides whether there is a
version between them. -/
theorem apart_gap (p q : CM) (hp : CanonP p) (hq : CanonP q) :
    (slowerC p q = true ∧ adjR (toR p) (toR q) = false) ↔ GapR (toR p) (toR q) := by
  constructor
  · intro ⟨s, n⟩
    exact apart_gapR _ _ (canonP_ok hp) (canonP_ok hq)
      (slowerC_toR' p q (canonP_isPiece hp) (canonP_isPiece hq) s) n
  · intro ⟨g, hg, bl, ab⟩
    refine ⟨slower_of_gap p q hp hq g hg (fun v hv av => bl v hv (by rwa [allows_toR' p (canonP_isPiece hp)]))
      (fun w hw aw => ab w hw (by rwa [allows_toR' q (canonP_isPiece hq)])), ?_⟩
    obtain ⟨x, ex, xg, xi⟩ := canon_hi hp hg bl
    obtain ⟨m, em, gm, mi⟩ := canon_lo hq hg ab
    have hx : VOK x := by have := (canonP_ok hp).2; rw [ex] at this; exact this
    have hm : VOK m := by have := (canonP_ok hq).1; rw [em] at this; exact this
    simp only [adjR, succE, ex, em, oeqB, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
    refine ⟨?_, ?_⟩
    · by_cases e : vc x m = .eq
      · right
        have i1 : (toR p).ih = false := by
          cases i : (toR p).ih
          · rfl
          · have := vc_lt_le (xi i) gm
            rw [e] at this; cases this
        have i2 : (toR q).il = false := by
          cases i : (toR q).il
          · rfl
          · have := vc_le_lt xg (mi i)
            rw [e] at this; cases this
        simp [i1, i2]
      · left; simpa using e
    · cases i1 : (toR p).ih
      · simp
      cases i2 : (toR q).il
      · simp
      cases pe : predEq m x
      · simp
      · have nx := (predEq_iff hx hm).mp pe
        have := next_least x g hx.2.2.2 hg.2.2.2 (xi i1)
        rw [nx] at this
        have := vc_le_lt this (mi i2)
        rw [vc_refl] at this; cases this

/-! ### Ordered pieces -/

/-- Each range has a version between it and the next. -/
def ChainR : List RM → Prop
  | r :: s :: rest => GapR r s ∧ ChainR (s :: rest)
  | _ => True

theorem chainR_tail {r : RM} {rest : List RM} (h : ChainR (r :: rest)) : ChainR rest := by
  cases rest with
  | nil => trivial
  | cons => exact h.2

theorem chainR_append : ∀ (a b : List RM), ChainR a → ChainR b →
    (∀ x ∈ a.getLast?, ∀ y ∈ b.head?, GapR x y) → ChainR (a ++ b)
  | [], _, _, hb, _ => hb
  | [x], [], _, _, _ => trivial
  | [x], y :: b, _, hb, h => ⟨h x rfl y rfl, hb⟩
  | x :: y :: a, b, ⟨hxy, ha⟩, hb, h => ⟨hxy, chainR_append (y :: a) b ha hb (fun u hu v hv => h u (by
      simpa [List.getLast?_cons_cons] using hu) v hv)⟩

theorem chainR_append_left : ∀ (a b : List RM), ChainR (a ++ b) → ChainR a
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: y :: a, b, h => ⟨h.1, chainR_append_left (y :: a) b h.2⟩

theorem chainR_end : ∀ (a : List RM) (x y : RM), ChainR (a ++ [x, y]) → GapR x y
  | [], _, _, h => h.1
  | [_], _, _, h => h.2.1
  | _ :: b :: a, x, y, h => chainR_end (b :: a) x y h.2

/-- The pieces of a union, as `ChainA` orders them. -/
theorem chainA_chainR : ∀ (ps : List CM), (∀ p ∈ ps, CanonP p) → ChainA ps → ChainR (ps.map toR)
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | p :: q :: rest, oks, ⟨a, chain⟩ =>
    ⟨(apart_gap p q (oks p List.mem_cons_self) (oks q (by simp))).mp a,
      chainA_chainR (q :: rest) (fun x hx => oks x (List.mem_cons_of_mem _ hx)) chain⟩

theorem chainR_chainA : ∀ (ps : List CM), (∀ p ∈ ps, CanonP p) → ChainR (ps.map toR) → ChainA ps
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | p :: q :: rest, oks, ⟨a, chain⟩ =>
    ⟨(apart_gap p q (oks p List.mem_cons_self) (oks q (by simp))).mpr a,
      chainR_chainA (q :: rest) (fun x hx => oks x (List.mem_cons_of_mem _ hx)) chain⟩

/-- The pieces of an ordered list of at least two pieces each have a bound. -/
theorem chain_bounded : ∀ (cs : List CM), (∀ c ∈ cs, CanonP c) → 2 ≤ cs.length → ChainR (cs.map toR) →
    ∀ c ∈ cs, ((toR c).lo.isSome || (toR c).hi.isSome) = true
  | [], _, h, _ => by simp at h
  | [_], _, h, _ => by simp at h
  | p :: q :: rest, ok, _, ⟨⟨g, hg, bl, ab⟩, chain⟩ => by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · obtain ⟨x, ex, -⟩ := canon_hi (ok c List.mem_cons_self) hg bl
      simp [ex]
    · rcases List.mem_cons.mp hc with rfl | hc
      · obtain ⟨m, em, -⟩ := canon_lo (ok c (by simp)) hg ab
        simp [em]
      · exact chain_bounded (q :: rest) (fun x hx => ok x (List.mem_cons_of_mem _ hx))
          (by simp; exact List.length_pos_of_mem hc) chain c (List.mem_cons_of_mem _ hc)

/-- A union of ordered pieces in canonical form is valid. -/
theorem union_valid_of (cs : List CM) (hl : 2 ≤ cs.length) (ok : ∀ c ∈ cs, CanonP c) (chain : ChainR (cs.map toR)) :
    ValidO (.union cs) := by
  have b := chain_bounded cs ok hl chain
  refine .inl ⟨hl, fun c hc => ?_, chainR_chainA cs ok chain⟩
  have oc := ok c hc
  cases c with
  | ver x => exact oc
  | range y => exact ⟨oc, b _ hc⟩
  | _ => exact oc.elim

/-! ### `from_list/1` -/

/-- A piece `from_list/1` normalizes to a piece in canonical form. -/
def PartC (c : CM) : Prop := isPiece c = true ∧ AccOK c ∧ NonE (toR c)

theorem canonP_partC {c : CM} (h : CanonP c) : PartC c := ⟨canonP_isPiece h, canonP_acc h, canonP_nonE h⟩

theorem partC_normC {c : CM} (h : PartC c) :
    CanonP (normC c) ∧ ∀ v, VOK v → allowsR (toR (normC c)) v = allowsR (toR c) v := by
  obtain ⟨pc, ac, w, hw, aw⟩ := h
  have sem : ∀ v, VOK v → allowsC (normC c) v = allowsR (toR c) v := fun v hv => by
    rw [allows_normC c ac v hv, allows_toR' c pc]
  rcases normC_canon c ac with e | cn
  · have := sem w hw
    rw [e, aw] at this
    cases this
  · exact ⟨cn, fun v hv => by rw [allows_toR' _ (canonP_isPiece cn), sem v hv]⟩

theorem fromLs_parts (cs : List CM) (ok : ∀ c ∈ cs, PartC c) : fromLs cs = cs.map normC := by
  unfold fromLs
  apply List.filter_eq_self.mpr
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  have := (partC_normC (ok c hc)).1
  cases e : normC c <;> rw [e] at this <;> first | exact this.elim | rfl

theorem chain_normC : ∀ (cs : List CM), (∀ c ∈ cs, PartC c) → ChainR (cs.map toR) →
    ChainR ((cs.map normC).map toR)
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | p :: q :: rest, ok, ⟨g, chain⟩ => by
    have sp := (partC_normC (ok p List.mem_cons_self)).2
    have sq := (partC_normC (ok q (by simp))).2
    refine ⟨gap_mono g (fun v hv av => by rwa [← sp v hv]) (fun v hv av => by rwa [← sq v hv]), ?_⟩
    exact chain_normC (q :: rest) (fun x hx => ok x (List.mem_cons_of_mem _ hx)) chain

/-- `from_list/1` on ordered pieces makes a valid constraint. -/
theorem fromL_valid (cs : List CM) (ok : ∀ c ∈ cs, PartC c) (chain : ChainR (cs.map toR)) : ValidO (fromL cs) := by
  have canon : ∀ c ∈ cs.map normC, CanonP c := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact (partC_normC (ok c hc)).1
  have ch := chain_normC cs ok chain
  rw [fromL, fromLs_parts cs ok]
  generalize cs.map normC = ns at canon ch
  match ns, canon, ch with
  | [], _, _ => exact .inl trivial
  | [c], canon, _ => exact .inl (canonP_validG (canon c List.mem_cons_self))
  | a :: b :: rest, canon, ch => exact union_valid_of _ (by simp) canon ch

end HexSolverLaws
