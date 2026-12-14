module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Erdős 949: reductions for the unrestricted problem

This file proves an equivalence with the symmetric case and supplies two
families of automatically independent sets, including their mixed union.
It does not assume any cardinal arithmetic beyond Mathlib's standard axioms.
It does not prove the unrestricted conjecture.

The positive-reflection method is also discussed in 1337isnot1337's
`midpoint-profiles-and-rational-fibers.md`; the individual midpoint-defect
construction appears in the published R3 reduction of Erdős 949. The Lean
proofs here are independent implementations.
-/

open Cardinal Set
open scoped Pointwise

namespace E949

def SumFree (S : Set ℝ) : Prop := ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S

/-- Repeated summands are included. -/
def Good (S A : Set ℝ) : Prop := A ⊆ Sᶜ ∧ A + A ⊆ Sᶜ

def Attained (S : Set ℝ) : Prop := ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ

def Symmetric (S : Set ℝ) : Prop := ∀ x : ℝ, -x ∈ S ↔ x ∈ S

def Reflect (S : Set ℝ) : Set ℝ := (S ∩ Ioi 0) ∪ -(S ∩ Ioi 0)

theorem Good.mono {S A B : Set ℝ} (hA : Good S A) (h : B ⊆ A) : Good S B :=
  ⟨h.trans hA.1, (Set.add_subset_add h h).trans hA.2⟩

theorem zero_notMem {S : Set ℝ} (hs : SumFree S) : (0 : ℝ) ∉ S := by
  intro hz
  exact hs 0 hz 0 hz (by simpa using hz)

theorem reflect_mem {x : ℝ} {S : Set ℝ} :
    x ∈ Reflect S ↔ (x ∈ S ∧ 0 < x) ∨ (-x ∈ S ∧ 0 < -x) := by
  simp only [Reflect, mem_union, mem_inter_iff, mem_Ioi, Set.mem_neg]

theorem symmetric_reflect (S : Set ℝ) : Symmetric (Reflect S) := by
  intro x
  rw [reflect_mem, reflect_mem, neg_neg, or_comm]

theorem sumFree_reflect {S : Set ℝ} (hs : SumFree S) : SumFree (Reflect S) := by
  intro a ha b hb hab
  rcases reflect_mem.mp ha with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
    rcases reflect_mem.mp hb with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
    rcases reflect_mem.mp hab with ⟨hc, hc'⟩ | ⟨hc, hc'⟩
  · exact hs _ ha _ hb hc
  · linarith
  · exact hs _ hb _ hc (by simpa only [show -b + (a + b) = a by ring] using ha)
  · exact hs _ ha _ hc (by simpa only [show a + -(a + b) = -b by ring] using hb)
  · exact hs _ ha _ hc (by simpa only [show -a + (a + b) = b by ring] using hb)
  · exact hs _ hb _ hc (by simpa only [show b + -(a + b) = -a by ring] using ha)
  · linarith
  · exact hs _ ha _ hb (by simpa only [neg_add] using hc)

theorem Good.neg_image {S A : Set ℝ} (h : Good S A) (he : Symmetric S) :
    Good S ((fun x : ℝ ↦ -x) '' A) := by
  refine ⟨?_, Set.add_subset_iff.mpr ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ hx'
    exact h.1 hx ((he x).mp hx')
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact Set.add_subset_iff.mp h.2 x hx y hy ((he (x + y)).mp (by rw [neg_add]; exact hxy))

theorem good_of_reflect_nonneg {S A : Set ℝ} (hs : SumFree S)
    (h : Good (Reflect S) A) (hpos : A ⊆ Ici 0) : Good S A := by
  have liftS : ∀ x : ℝ, 0 ≤ x → x ∈ S → x ∈ Reflect S := by
    intro x hx hxs
    exact reflect_mem.mpr (.inl ⟨hxs, lt_of_le_of_ne hx (fun he ↦
      zero_notMem hs (he.symm ▸ hxs))⟩)
  refine ⟨?_, Set.add_subset_iff.mpr ?_⟩
  · intro x hx hxs
    exact h.1 hx (liftS x (hpos hx) hxs)
  · intro x hx y hy hxy
    exact Set.add_subset_iff.mp h.2 x hx y hy (liftS _ (add_nonneg (hpos hx) (hpos hy)) hxy)

/-- Finite splitting at any infinite cardinal, including a singular one. -/
theorem half_large (A : Set ℝ) (h : ℵ₀ ≤ #A) :
    #(A ∩ Ici 0 : Set ℝ) = #A ∨ #(A ∩ Iic 0 : Set ℝ) = #A := by
  by_contra! hn
  have hp := lt_of_le_of_ne (mk_subtype_mono (inter_subset_left (s := A) (t := Ici 0))) hn.1
  have hm := lt_of_le_of_ne (mk_subtype_mono (inter_subset_left (s := A) (t := Iic 0))) hn.2
  have hi : A ⊆ (A ∩ Ici 0) ∪ (A ∩ Iic 0) := by
    intro x hx
    rcases le_total 0 x with h | h
    · exact .inl ⟨hx, h⟩
    · exact .inr ⟨hx, h⟩
  exact (lt_irrefl (#A)) ((mk_subtype_mono hi).trans_lt
    ((mk_union_le _ _).trans_lt (add_lt_of_lt h hp hm)))

/-- Fold either the nonnegative half or the nonpositive half, not both at once. -/
theorem fold_good {S A : Set ℝ} (hs : SumFree S)
    (h : Good (Reflect S) A) (hlarge : ℵ₀ ≤ #A) :
    ∃ B : Set ℝ, Good S B ∧ #B = #A ∧ B ⊆ Ici 0 := by
  rcases half_large A hlarge with hp | hm
  · exact ⟨A ∩ Ici 0, good_of_reflect_nonneg hs (h.mono inter_subset_left)
      inter_subset_right, hp, inter_subset_right⟩
  · let B := (fun x : ℝ ↦ -x) '' (A ∩ Iic 0)
    have hB : B ⊆ Ici 0 := by
      rintro _ ⟨x, hx, rfl⟩
      show (0 : ℝ) ≤ -x; exact neg_nonneg.mpr (show x ≤ 0 from hx.2)
    have hc : #B = #A := (mk_image_eq (show Function.Injective (fun x : ℝ ↦ -x)
        from neg_injective)).trans hm
    have hB' : Good (Reflect S) B :=
      (h.mono inter_subset_left).neg_image (symmetric_reflect S)
    exact ⟨B, good_of_reflect_nonneg hs hB' hB, hc, hB⟩

theorem attained_of_reflect {S : Set ℝ} (hs : SumFree S) (ht : Attained (Reflect S)) :
    Attained S := by
  obtain ⟨A, hA, hcard, hadd⟩ := ht
  obtain ⟨B, hB, hcard', -⟩ := fold_good hs (A := A) ⟨hA, hadd⟩
    (aleph0_le_continuum.trans_eq hcard.symm)
  exact ⟨B, hB.1, hcard'.trans hcard, hB.2⟩

theorem symmetry_reduction :
    (∀ S : Set ℝ, SumFree S → Attained S) ↔
    (∀ S : Set ℝ, SumFree S → Symmetric S → Attained S) := by
  constructor
  · exact fun h S hs _ ↦ h S hs
  · exact fun h S hs ↦ attained_of_reflect hs (h _ (sumFree_reflect hs) (symmetric_reflect S))

/-- The usual midpoint-defect fiber. -/
def E (S : Set ℝ) (h : ℝ) := {x : ℝ | x - h ∈ S ∧ x + h ∈ S ∧ x ∉ S}

/-- The reflection fiber centered at h. -/
def L (S : Set ℝ) (h : ℝ) := {x : ℝ | h + x ∈ S ∧ h - x ∈ S ∧ x ∉ S}

/-- The two fibers are jointly independent, including all mixed sums. -/
theorem good_fibers {S : Set ℝ} (hs : SumFree S) (h : ℝ) :
    Good S (E S h ∪ L S h) := by
  have shifted : ∀ x ∈ E S h ∪ L S h, x + h ∈ S := by
    rintro x (hx | hx)
    · exact hx.2.1
    · rw [add_comm]; exact hx.1
  refine ⟨?_, Set.add_subset_iff.mpr ?_⟩
  · rintro x (hx | hx) <;> exact hx.2.2
  · rintro x (hx | hx) y hy hxy
    · exact hs _ hx.1 _ (shifted y hy) (by
        rw [show x - h + (y + h) = x + y by ring]; exact hxy)
    · exact hs _ hx.2.1 _ hxy (by
        rw [show h - x + (x + y) = y + h by ring]; exact shifted y hy)

theorem good_E {S : Set ℝ} (hs : SumFree S) (h : ℝ) : Good S (E S h) :=
  (good_fibers hs h).mono subset_union_left

theorem good_L {S : Set ℝ} (hs : SumFree S) (h : ℝ) : Good S (L S h) :=
  (good_fibers hs h).mono subset_union_right

end E949

/-!
# Gluing at singular cardinals using a monotone rank budget

For a family of good sets of unbounded sizes below a singular κ, either
one can select κ mutually compatible points from their union, or a fixed
point in the union has unboundedly many conflicts inside individual blocks.
No regularity or definability of the forbidden set is assumed.

The conflict principle is also discussed in the singular-block notes of
1337isnot1337. The proof here uses a least feasible cardinal budget and
one application of Zorn's lemma, without a recursively chosen block chain.
-/
open Cardinal Set
open scoped Pointwise

namespace E949

/-- A singular cardinal admits a small family cofinal in its smaller cardinals. -/
theorem small_cardinal_cover {κ : Cardinal.{0}} (hk : κ.IsSingular) :
    ∃ (J : Type) (f : J → Cardinal.{0}), #J < κ ∧ (∀ j, f j < κ) ∧
      ∀ c < κ, ∃ j, c ≤ f j := by
  obtain ⟨s, hs, he⟩ := Order.exists_cof_eq κ.ord.ToType
  let r : κ.ord.ToType → κ.ord.ToType → Prop := (· < ·)
  have hr : Ordinal.type r = κ.ord := Ordinal.type_toType _
  refine ⟨s, fun j ↦ (Ordinal.typein r j.val).card, ?_, ?_, ?_⟩
  · rw [he, Ordinal.cof_toType]
    exact hk.cof_ord_lt
  · intro j
    exact Cardinal.lt_ord.mp ((Ordinal.typein_lt_type r j.val).trans_eq hr)
  · intro c hc
    have hc' : c.ord < Ordinal.type r := by rw [hr]; exact ord_lt_ord.mpr hc
    obtain ⟨j, hj, hle⟩ := hs (Ordinal.enum r ⟨c.ord, hc'⟩)
    refine ⟨⟨j, hj⟩, ?_⟩
    have h := Ordinal.card_le_card ((Ordinal.typein_le_typein r).mpr (not_lt.mpr hle))
    rw [Ordinal.typein_enum, card_ord] at h
    exact h

variable {ι : Type*} {κ : Cardinal.{0}} {S : Set ℝ}

/-- Small rank windows need not work for an entire given block. Instead some
window in some block exceeds any prescribed size below κ. -/
theorem rank_slice (hk : κ.IsSingular) (Y : ι → Set ℝ)
    (hu : ∀ c < κ, ∃ i, c < #(Y i)) (r : ℝ → Cardinal.{0})
    (hr : ∀ x, r x < κ) (c : Cardinal.{0}) (hc : c < κ) :
    ∃ ρ < κ, ∃ i, c < #(Y i ∩ {x | r x ≤ ρ} : Set ℝ) := by
  obtain ⟨J, f, hj, hf, hcov⟩ := small_cardinal_cover hk
  obtain ⟨i, hi⟩ := hu (#J * c) (mul_lt_of_lt hk.aleph0_le hj hc)
  by_contra! hn
  have sub : Y i ⊆ ⋃ j, (Y i ∩ {x | r x ≤ f j} : Set ℝ) := by
    intro x hx
    obtain ⟨j, hjx⟩ := hcov _ (hr x)
    exact mem_iUnion.mpr ⟨j, hx, hjx⟩
  exact hi.not_ge ((mk_subtype_mono sub).trans ((mk_iUnion_le _).trans
    (mul_le_mul' le_rfl (ciSup_le' fun j ↦ hn _ (hf j) i))))

/-- At each size c, the least rank cap whose slice can exceed c is monotone
as long as c stays below κ. -/
theorem rank_budget (hk : κ.IsSingular) (Y : ι → Set ℝ)
    (hu : ∀ c < κ, ∃ i, c < #(Y i)) (r : ℝ → Cardinal.{0})
    (hr : ∀ x, r x < κ) :
    ∃ φ : Cardinal.{0} → Cardinal.{0},
      (∀ c < κ, φ c < κ ∧ ∃ i, c < #(Y i ∩ {x | r x ≤ φ c} : Set ℝ)) ∧
      ∀ a b, a ≤ b → b < κ → φ a ≤ φ b := by
  let P := fun c : Cardinal.{0} ↦
    {ρ : Cardinal.{0} | ρ < κ ∧ ∃ i, c < #(Y i ∩ {x | r x ≤ ρ} : Set ℝ)}
  have hit : ∀ c < κ, sInf (P c) ∈ P c :=
    fun c hc ↦ csInf_mem (show (P c).Nonempty from rank_slice hk Y hu r hr c hc)
  refine ⟨fun c ↦ sInf (P c), hit, ?_⟩
  intro a b hab hb
  obtain ⟨hcap, i, hi⟩ := hit b hb
  exact csInf_le (OrderBot.bddBelow _) ⟨hcap, i, hab.trans_lt hi⟩

/-- The budget condition is closed under unions of chains. -/
theorem maximal_budget (U : Set ℝ) (r : ℝ → Cardinal.{0})
    (budget : Cardinal.{0} → Cardinal.{0})
    (hm : ∀ a b, a ≤ b → b < κ → budget a ≤ budget b)
    (hn : ∀ A ⊆ U, Good S A → #A < κ) :
    ∃ A : Set ℝ, A ⊆ U ∧ Good S A ∧ (∀ x ∈ A, r x ≤ budget (#A)) ∧
      ∀ B ⊆ U, Good S B → (∀ x ∈ B, r x ≤ budget (#B)) → A ⊆ B → B ⊆ A := by
  let C := {A : Set ℝ | A ⊆ U ∧ Good S A ∧ ∀ x ∈ A, r x ≤ budget (#A)}
  have chain : ∀ D ⊆ C, IsChain (· ⊆ ·) D → ∃ B ∈ C, ∀ T ∈ D, T ⊆ B := by
    intro D hD hc
    have hu : ⋃₀ D ⊆ U := sUnion_subset fun T ht ↦ (hD ht).1
    have hg : Good S (⋃₀ D) := by
      refine ⟨sUnion_subset fun T ht ↦ (hD ht).2.1.1, Set.add_subset_iff.mpr ?_⟩
      rintro x ⟨A, ha, hx⟩ y ⟨B, hb, hy⟩
      obtain ⟨W, hw, haw, hbw⟩ := hc.directedOn _ ha _ hb
      exact Set.add_subset_iff.mp (hD hw).2.1.2 x (haw hx) y (hbw hy)
    refine ⟨⋃₀ D, ⟨hu, hg, ?_⟩, fun T ht ↦ subset_sUnion_of_mem ht⟩
    rintro x ⟨T, ht, hx⟩
    exact ((hD ht).2.2 _ hx).trans (hm _ _
      (mk_subtype_mono (subset_sUnion_of_mem ht)) (hn _ hu hg))
  obtain ⟨A, ⟨ha, hg, hr⟩, hmax⟩ := zorn_subset C chain
  exact ⟨A, ha, hg, hr, fun B hb hg' hr' ↦ hmax ⟨hb, hg', hr'⟩⟩

theorem good_union {A B : Set ℝ} (ha : Good S A) (hb : Good S B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x + y ∉ S) : Good S (A ∪ B) := by
  refine ⟨union_subset ha.1 hb.1, Set.add_subset_iff.mpr ?_⟩
  rintro x (hx | hx) y (hy | hy)
  · exact Set.add_subset_iff.mp ha.2 x hx y hy
  · exact h x hx y hy
  · rw [add_comm]; exact h y hy x hx
  · exact Set.add_subset_iff.mp hb.2 x hx y hy

/-- Local bounds on each point's conflicts suffice. No simultaneous bound
on the entire union, and no regularity of κ, is being smuggled in. -/
theorem glue_of_ranks (hk : κ.IsSingular) (Y : ι → Set ℝ)
    (hy : ∀ i, Good S (Y i)) (hu : ∀ c < κ, ∃ i, c < #(Y i))
    (r : ℝ → Cardinal.{0}) (hr : ∀ x, r x < κ)
    (hx : ∀ x ∈ ⋃ i, Y i, ∀ i, #(Y i ∩ {y | x + y ∈ S} : Set ℝ) ≤ r x) :
    ∃ A ⊆ ⋃ i, Y i, Good S A ∧ #A = κ := by
  classical
  let U := ⋃ i, Y i
  by_contra hn
  have small : ∀ A ⊆ U, Good S A → #A < κ := by
    intro A ha hg
    by_contra! hh
    obtain ⟨B, hb, hcard⟩ := le_mk_iff_exists_subset.mp hh
    exact hn ⟨B, hb.trans ha, hg.mono hb, hcard⟩
  obtain ⟨φ, hit, hm⟩ := rank_budget hk Y hu r hr
  obtain ⟨A, ha, hg, hrA, hmax⟩ := maximal_budget U r φ hm small
  have hA := small A ha hg
  let c := max ℵ₀ (max (#A) (φ (#A)))
  have hω : ℵ₀ < κ := lt_of_le_of_ne hk.aleph0_le
    (fun he ↦ not_isSingular_aleph0 (he.symm ▸ hk))
  have hc : c < κ := max_lt hω (max_lt hA (hit _ hA).1)
  have hinf : ℵ₀ ≤ c := le_max_left _ _
  have hAc : #A ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hφc : φ (#A) ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨i, hi⟩ := (hit c hc).2
  let B : Set ℝ := Y i ∩ {x | r x ≤ φ c}
  let D : Set ℝ := ⋃ x ∈ A, (Y i ∩ {y | x + y ∈ S} : Set ℝ)
  have hd : #D ≤ c := by
    refine (mk_biUnion_le _ _).trans (mul_le_of_le hinf hAc (ciSup_le' ?_))
    intro x
    exact (hx x (ha x.2) i).trans ((hrA x x.2).trans hφc)
  have hlarge : c < #(B \ D : Set ℝ) := by
    by_contra! hh
    have sub : B ⊆ (B \ D) ∪ D := by
      intro x hxb
      rcases em (x ∈ D) with h | h
      · exact Or.inr h
      · exact Or.inl ⟨hxb, h⟩
    exact hi.not_ge ((mk_subtype_mono sub).trans
      ((mk_union_le _ _).trans (add_le_of_le hinf hh hd)))
  have hbu : B \ D ⊆ U := fun _ hb ↦ mem_iUnion.mpr ⟨i, hb.1.1⟩
  have hsub : A ∪ (B \ D) ⊆ U := union_subset ha hbu
  have hg' : Good S (A ∪ (B \ D)) := by
    refine good_union hg ((hy i).mono (fun _ hb ↦ hb.1.1)) ?_
    intro x hxa y hyb hxy
    exact hyb.2 (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxa, hyb.1.1, hxy⟩⟩)
  have hcard : c < #(A ∪ (B \ D) : Set ℝ) :=
    hlarge.trans_le (mk_subtype_mono subset_union_right)
  have hnew := small _ hsub hg'
  have hr' : ∀ x ∈ A ∪ (B \ D), r x ≤ φ (#(A ∪ (B \ D) : Set ℝ)) := by
    rintro x (hxa | hxb)
    · exact (hrA x hxa).trans (hm _ _ (hAc.trans hcard.le) hnew)
    · exact hxb.1.2.trans (hm _ _ hcard.le hnew)
  have hext := hmax _ hsub hg' hr' subset_union_left
  exact hcard.not_ge ((mk_subtype_mono hext).trans hAc)

/-- The obstruction is a single fixed point, not a point depending on the
block or on the requested cardinal. -/
theorem glue_or_conflict (hk : κ.IsSingular) (Y : ι → Set ℝ)
    (hy : ∀ i, Good S (Y i)) (hu : ∀ c < κ, ∃ i, c < #(Y i)) :
    (∃ A ⊆ ⋃ i, Y i, Good S A ∧ #A = κ) ∨
    (∃ x ∈ ⋃ i, Y i, ∀ ρ < κ, ∃ i, ρ < #(Y i ∩ {y | x + y ∈ S} : Set ℝ)) := by
  classical
  apply or_iff_not_imp_right.mpr
  intro hn
  push Not at hn
  have h : ∀ x : ℝ, ∃ c < κ,
      x ∈ ⋃ i, Y i → ∀ i, #(Y i ∩ {y | x + y ∈ S} : Set ℝ) ≤ c := by
    intro x
    by_cases hx : x ∈ ⋃ i, Y i
    · obtain ⟨c, hc, hb⟩ := hn x hx
      exact ⟨c, hc, fun _ ↦ hb⟩
    · exact ⟨0, hk.pos, fun hh ↦ (hx hh).elim⟩
  choose r hr hx using h
  exact glue_of_ranks hk Y hy hu r hr hx

end E949

/-!
# Uniform bounds for mixed defect fibers at a singular cardinal
The common bound is a hypothesis on good subsets of T. A pointwise
bound depending on the direction is not silently made uniform.
-/
open Cardinal Set
open scoped Pointwise
namespace E949

def BoundedAt (S T : Set ℝ) (c : Cardinal.{0}) : Prop :=
  ∀ A ⊆ T, Good S A → #A ≤ c

/-- The union of the two fibers in a fixed direction still consumes only
one copy of the common cardinal bound. -/
theorem fiber_bound {S T : Set ℝ} (hs : SumFree S) {c : Cardinal.{0}}
    (h : BoundedAt S T c) (h₀ : ℝ) :
    #(T ∩ (E S h₀ ∪ L S h₀) : Set ℝ) ≤ c :=
  h _ inter_subset_left ((good_fibers hs h₀).mono inter_subset_right)

theorem mixed_bound {S T : Set ℝ} (hs : SumFree S) {c : Cardinal.{0}}
    (h : BoundedAt S T c) (H : Set ℝ) :
    #(T ∩ ⋃ d ∈ H, (E S d ∪ L S d) : Set ℝ) ≤ #H * c := by
  have he : T ∩ ⋃ d ∈ H, (E S d ∪ L S d) = ⋃ d ∈ H, T ∩ (E S d ∪ L S d) := by
    simp only [inter_iUnion]
  rw [he]
  refine (mk_biUnion_le _ _).trans ?_
  exact mul_le_mul' le_rfl (ciSup_le' (fun d : H ↦ fiber_bound hs h d.1))

theorem mixed_small {S T H : Set ℝ} (hs : SumFree S) {c : Cardinal.{0}}
    (h : BoundedAt S T c) (hc : c < 𝔠) (hH : #H < 𝔠) :
    #(T ∩ ⋃ d ∈ H, (E S d ∪ L S d) : Set ℝ) < 𝔠 :=
  (mixed_bound hs h H).trans_lt (mul_lt_of_lt aleph0_le_continuum hH hc)

/-- Even without a uniform cardinal bound, any set of points jointly covered
pairwise by mixed fibers is good. There need not be a common direction. -/
theorem good_of_pairwise_fibers {S A : Set ℝ} (hs : SumFree S)
    (h : ∀ x ∈ A, ∀ y ∈ A, ∃ d : ℝ, x ∈ E S d ∪ L S d ∧ y ∈ E S d ∪ L S d) :
    Good S A := by
  refine ⟨?_, Set.add_subset_iff.mpr ?_⟩
  · intro x hx
    obtain ⟨d, hd, -⟩ := h x hx x hx
    exact (good_fibers hs d).1 hd
  · intro x hx y hy
    obtain ⟨d, hx', hy'⟩ := h x hx y hy
    exact Set.add_subset_iff.mp (good_fibers hs d).2 x hx' y hy'

end E949

/-!
# Uniform hitting with prescribed ranks

A counterexample at a singular cardinal forces a simultaneous bound on
a good hitting set, the ranks of its points, and every good subset left
unhit. The rank function may be arbitrary and need only be bounded
pointwise below the target.

This is a new Lean proof of the hitting principle in the singular-block
notes of 1337isnot1337. Instead of transfinite recursion we maximize a
chain of stages. Each strict increase pays for every earlier point rank.
-/
open Cardinal Set
open scoped Pointwise

namespace E949

def Avoid (S T A : Set ℝ) : Set ℝ :=
  {y ∈ T | ∀ x ∈ A, x + y ∉ S}

def RankBound (r : ℝ → Cardinal.{0}) (A : Set ℝ) (ρ : Cardinal.{0}) : Prop :=
  ∀ x ∈ A, r x ≤ ρ

def Stage (S T : Set ℝ) (κ : Cardinal.{0}) (r : ℝ → Cardinal.{0}) (A : Set ℝ) : Prop :=
  A ⊆ T ∧ Good S A ∧ ∃ ρ < κ, RankBound r A ρ

def StageChain (S T : Set ℝ) (κ : Cardinal.{0}) (r : ℝ → Cardinal.{0})
    (C : Set (Set ℝ)) : Prop :=
  (∀ A ∈ C, Stage S T κ r A) ∧
  ∀ A ∈ C, ∀ B ∈ C, (A ⊆ B ∨ B ⊆ A) ∧ (¬ B ⊆ A → RankBound r A (#B))

variable {S T : Set ℝ} {κ : Cardinal.{0}} {r : ℝ → Cardinal.{0}} {C : Set (Set ℝ)}

theorem maximal_stages (S T : Set ℝ) (κ : Cardinal.{0}) (r : ℝ → Cardinal.{0}) :
    ∃ C : Set (Set ℝ), StageChain S T κ r C ∧
      ∀ D, StageChain S T κ r D → C ⊆ D → D ⊆ C := by
  apply zorn_subset {C | StageChain S T κ r C}
  intro D hD hchain
  refine ⟨⋃₀ D, ⟨?_, ?_⟩, fun C hc ↦ subset_sUnion_of_mem hc⟩
  · rintro A ⟨C, hc, ha⟩
    exact (hD hc).1 _ ha
  · rintro A ⟨C₁, h₁, ha⟩ B ⟨C₂, h₂, hb⟩
    obtain ⟨C, hc, hc₁, hc₂⟩ := hchain.directedOn _ h₁ _ h₂
    exact (hD hc).2 A (hc₁ ha) B (hc₂ hb)

theorem StageChain.union_good (hc : StageChain S T κ r C) :
    ⋃₀ C ⊆ T ∧ Good S (⋃₀ C) := by
  refine ⟨sUnion_subset fun A ha ↦ (hc.1 A ha).1,
    sUnion_subset fun A ha ↦ (hc.1 A ha).2.1.1, Set.add_subset_iff.mpr ?_⟩
  rintro x ⟨A, ha, hx⟩ y ⟨B, hb, hy⟩
  rcases (hc.2 A ha B hb).1 with hab | hba
  · exact Set.add_subset_iff.mp (hc.1 B hb).2.1.2 x (hab hx) y hy
  · exact Set.add_subset_iff.mp (hc.1 A ha).2.1.2 x hx y (hba hy)

/-- If there is a last stage, it supplies its own bound. Otherwise a later
stage pays for each point, and the size of the union is a common bound. -/
theorem StageChain.bound (hc : StageChain S T κ r C)
    (hu : #(⋃₀ C) < κ) : ∃ ρ < κ, RankBound r (⋃₀ C) ρ := by
  by_cases h : ∃ A ∈ C, ∀ B ∈ C, B ⊆ A
  · obtain ⟨A, ha, hlast⟩ := h
    obtain ⟨ρ, hρ, hr⟩ := (hc.1 A ha).2.2
    exact ⟨ρ, hρ, fun x hx ↦ hr x (sUnion_subset hlast hx)⟩
  · push Not at h
    refine ⟨#(⋃₀ C), hu, ?_⟩
    rintro x ⟨A, ha, hx⟩
    obtain ⟨B, hb, hba⟩ := h A ha
    exact ((hc.2 A ha B hb).2 hba x hx).trans (mk_subtype_mono (subset_sUnion_of_mem hb))

theorem StageChain.append (hc : StageChain S T κ r C) {B : Set ℝ}
    (hb : Stage S T κ r B) (hsub : ⋃₀ C ⊆ B) (hpay : RankBound r (⋃₀ C) (#B)) :
    StageChain S T κ r (insert B C) := by
  constructor
  · rintro A (rfl | ha)
    · exact hb
    · exact hc.1 _ ha
  · rintro A (rfl | ha) D (rfl | hd)
    · exact ⟨.inl Subset.rfl, fun h ↦ (h Subset.rfl).elim⟩
    · have h := (subset_sUnion_of_mem hd).trans hsub
      exact ⟨.inr h, fun hn ↦ (hn h).elim⟩
    · exact ⟨.inl ((subset_sUnion_of_mem ha).trans hsub),
        fun _ x hx ↦ hpay x (subset_sUnion_of_mem ha hx)⟩
    · exact hc.2 _ ha _ hd

/-- When good subsets of T have unbounded sizes, one rank-bounded good
subset exceeds any prescribed cardinal below κ. -/
theorem good_rank_slice (hk : κ.IsSingular) (T : Set ℝ)
    (hr : ∀ x ∈ T, r x < κ)
    (h : ∀ c < κ, ¬ BoundedAt S T c) (c : Cardinal.{0}) (hc : c < κ) :
    ∃ A : Set ℝ, Stage S T κ r A ∧ c < #A := by
  classical
  let J := {A : Set ℝ // A ⊆ T ∧ Good S A}
  let Y : J → Set ℝ := fun A ↦ A.val
  have hu : ∀ b < κ, ∃ i : J, b < #(Y i) := by
    intro b hb
    have h' := h b hb
    unfold BoundedAt at h'
    push Not at h'
    obtain ⟨A, ha, hg, hm⟩ := h'
    exact ⟨⟨A, ha, hg⟩, hm⟩
  let r' : ℝ → Cardinal.{0} := fun x ↦ if x ∈ T then r x else 0
  have hr' : ∀ x, r' x < κ := by
    intro x
    dsimp [r']
    split
    · exact hr x ‹_›
    · exact hk.pos
  obtain ⟨ρ, hρ, i, hi⟩ := rank_slice hk Y hu r' hr' c hc
  refine ⟨_, ⟨inter_subset_left.trans i.2.1, i.2.2.mono inter_subset_left, ρ, hρ, ?_⟩, hi⟩
  intro x hx
  have ht : x ∈ T := i.2.1 hx.1
  have hle : r' x ≤ ρ := hx.2
  simpa [r', ht] using hle

/-- The assumption is local: good sets inside T do not attain κ. -/
theorem uniform_hitting (hk : κ.IsSingular) (S T : Set ℝ)
    (hn : ∀ A ⊆ T, Good S A → #A < κ)
    (r : ℝ → Cardinal.{0}) (hr : ∀ x ∈ T, r x < κ) :
    ∃ A ⊆ T, Good S A ∧ ∃ ρ < κ, #A ≤ ρ ∧ RankBound r A ρ ∧
      BoundedAt S (Avoid S T A) ρ := by
  classical
  obtain ⟨C, hc, hmax⟩ := maximal_stages S T κ r
  obtain ⟨hu, hg⟩ := hc.union_good
  have hcard := hn _ hu hg
  obtain ⟨σ, hσ, hrank⟩ := hc.bound hcard
  have halt : ∃ c < κ, BoundedAt S (Avoid S T (⋃₀ C)) c := by
    by_contra! h
    have hcap := max_lt hcard hσ
    obtain ⟨D, ⟨hd, hdg, τ, hτ, hrd⟩, hbig⟩ := good_rank_slice hk
      (Avoid S T (⋃₀ C)) (r := r) (fun x hx ↦ hr x hx.1) h _ hcap
    have hnew : Stage S T κ r (⋃₀ C ∪ D) := by
      refine ⟨union_subset hu (fun x hx ↦ (hd hx).1),
        good_union hg hdg (fun x hx y hy ↦ (hd hy).2 x hx),
        max σ τ, max_lt hσ hτ, ?_⟩
      rintro x (hx | hx)
      · exact (hrank x hx).trans (le_max_left _ _)
      · exact (hrd x hx).trans (le_max_right _ _)
    have hpay : RankBound r (⋃₀ C) (#(⋃₀ C ∪ D : Set ℝ)) := by
      intro x hx
      exact (hrank x hx).trans ((le_max_right _ _).trans
        (hbig.le.trans (mk_subtype_mono subset_union_right)))
    have hchain := hc.append hnew subset_union_left hpay
    have hmem := hmax _ hchain (subset_insert _ _) (mem_insert _ _)
    have hle : D ⊆ ⋃₀ C := subset_union_right.trans (subset_sUnion_of_mem hmem)
    exact hbig.not_ge ((mk_subtype_mono hle).trans (le_max_left _ _))
  obtain ⟨c, hc', hb⟩ := halt
  refine ⟨_, hu, hg, max (max (#(⋃₀ C)) σ) c,
    max_lt (max_lt hcard hσ) hc', (le_max_left _ _).trans (le_max_left _ _), ?_, ?_⟩
  · intro x hx
    exact (hrank x hx).trans ((le_max_right _ _).trans (le_max_left _ _))
  · intro B hs hB
    exact (hb _ hs hB).trans (le_max_right _ _)

/-- An arbitrary initial good set of bounded rank can be retained. -/
theorem uniform_hitting_extending (hk : κ.IsSingular) (S T : Set ℝ)
    (hn : ∀ A ⊆ T, Good S A → #A < κ)
    (r : ℝ → Cardinal.{0}) (hr : ∀ x ∈ T, r x < κ)
    (A₀ : Set ℝ) (h₀ : Stage S T κ r A₀) :
    ∃ A ⊆ T, A₀ ⊆ A ∧ Good S A ∧ ∃ ρ < κ, #A ≤ ρ ∧ RankBound r A ρ ∧
      BoundedAt S (Avoid S T A) ρ := by
  obtain ⟨hT, hg, σ, hσ, hr₀⟩ := h₀
  have hsub : Avoid S T A₀ ⊆ T := fun _ h ↦ h.1
  obtain ⟨D, hd, hdg, τ, hτ, -, hrd, hb⟩ := uniform_hitting hk S (Avoid S T A₀)
    (fun A ha ↦ hn A (ha.trans hsub)) r (fun x hx ↦ hr x (hsub hx))
  have he := union_subset hT (hd.trans hsub)
  have hg' := good_union hg hdg (fun x hx y hy ↦ (hd hy).2 x hx)
  refine ⟨_, he, subset_union_left, hg', max (#(A₀ ∪ D : Set ℝ)) (max σ τ),
    max_lt (hn _ he hg') (max_lt hσ hτ), le_max_left _ _, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact (hr₀ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hrd x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro B hs hB
    have hi : B ⊆ Avoid S (Avoid S T A₀) D := by
      intro y hy
      exact ⟨⟨(hs hy).1, fun x hx ↦ (hs hy).2 _ (Or.inl hx)⟩,
        fun x hx ↦ (hs hy).2 _ (Or.inr hx)⟩
    exact (hb B hi hB).trans ((le_max_right _ _).trans (le_max_right _ _))

end E949

/-!
# Erdős 949: dyadic interpolation on a translated rational line

For each fixed direction, one exceptional set below the continuum suffices
for all rational subsegments and all finite dyadic depths simultaneously.
The sole cardinal hypothesis on the input fibers is pointwise smallness.
The use of cofinality is explicit and does not assume regularity.
This implements the midpoint principle also used in the regular-cardinal
work of Dominik-O22 and in the notes of 1337isnot1337.
-/
open Cardinal Set

namespace E949

def SmallE (S : Set ℝ) : Prop := ∀ d : ℝ, #(E S d) < 𝔠

theorem smallE_of_not_attained {S : Set ℝ} (hs : SumFree S)
    (hn : ¬ Attained S) : SmallE S := by
  intro d
  have h := good_E hs d
  have hu : #(E S d) ≤ 𝔠 := by rw [← mk_real]; exact mk_set_le _
  exact lt_of_le_of_ne hu fun he ↦ hn ⟨_, h.1, he, h.2⟩

theorem continuum_cof : ℵ₀ < (𝔠 : Cardinal.{0}).ord.cof := by
  rw [← two_power_aleph0]
  exact lt_cof_ord_power le_rfl one_lt_two

theorem small_union {ι : Type} (hk : #ι < (𝔠 : Cardinal.{0}).ord.cof)
    (f : ι → Set ℝ) (hf : ∀ i, #(f i) < 𝔠) :
    #(⋃ i, f i) < 𝔠 :=
  (mk_iUnion_le f).trans_lt (mul_lt_of_lt aleph0_le_continuum
    (hk.trans_le (Ordinal.cof_ord_le _)) (iSup_lt_of_lt_cof_ord hk hf))

/-- One small exceptional set enforces all the selected midpoint tests. -/
theorem simultaneous_tests {S : Set ℝ} (he : SmallE S) {ι : Type}
    (hι : #ι < (𝔠 : Cardinal.{0}).ord.cof) (u v : ι → ℝ) :
    ∃ Z : Set ℝ, #Z < 𝔠 ∧ ∀ x ∉ Z, ∀ i, x + u i ∈ S → x + v i ∈ S →
      x + (u i + v i) / 2 ∈ S := by
  let bad : ι → Set ℝ := fun i ↦
    (fun z : ℝ ↦ z - (u i + v i) / 2) '' E S ((v i - u i) / 2)
  refine ⟨⋃ i, bad i, small_union hι bad (fun i ↦ mk_image_le.trans_lt (he _)), ?_⟩
  intro x hx i hu hv
  by_contra hn
  apply hx
  refine mem_iUnion.mpr ⟨i, x + (u i + v i) / 2, ⟨?_, ?_, hn⟩, ?_⟩
  · rw [show x + (u i + v i) / 2 - (v i - u i) / 2 = x + u i by ring]
    exact hu
  · rw [show x + (u i + v i) / 2 + (v i - u i) / 2 = x + v i by ring]
    exact hv
  · ring

def MidClosed (P : ℚ → Prop) : Prop :=
  ∀ a b : ℚ, P a → P b → P ((a + b) / 2)

theorem line_midpoints {S : Set ℝ} (he : SmallE S) (d : ℝ) :
    ∃ Z : Set ℝ, #Z < 𝔠 ∧ ∀ x ∉ Z, MidClosed (fun r : ℚ ↦ x + (r : ℝ) * d ∈ S) := by
  have hi : #(ℚ × ℚ) < (𝔠 : Cardinal.{0}).ord.cof := by
    rw [mk_prod, Cardinal.mkRat, lift_id, aleph0_mul_aleph0]
    exact continuum_cof
  obtain ⟨Z, hz, h⟩ := simultaneous_tests he hi
    (fun p ↦ (p.1 : ℝ) * d) (fun p ↦ (p.2 : ℝ) * d)
  refine ⟨Z, hz, ?_⟩
  intro x hx u v hu hv
  have hh := h x hx (u, v) hu hv
  change x + ((↑u : ℝ) * d + (↑v : ℝ) * d) / 2 ∈ S at hh
  push_cast
  rw [show ((↑u : ℝ) + ↑v) / 2 * d = (↑u * d + ↑v * d) / 2 by ring]
  exact hh

theorem dyadic {P : ℚ → Prop} (hm : MidClosed P) (h₀ : P 0) (h₁ : P 1)
    (n k : ℕ) (hk : k ≤ 2 ^ n) : P ((k : ℚ) / 2 ^ n) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 ∨ k = 1 := by simp only [pow_zero] at hk; omega
    rcases this with rfl | rfl
    · simpa using h₀
    · simpa using h₁
  | succ n ih =>
    rw [pow_succ] at hk
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hj' : j ≤ 2 ^ n := by omega
      rw [hj]
      convert ih j hj' using 1
      push_cast
      rw [pow_succ]; ring
    · have hj' : j + 1 ≤ 2 ^ n := by omega
      rw [hj]
      convert hm _ _ (ih j (by omega)) (ih (j+1) hj') using 1
      push_cast
      rw [pow_succ]; ring

theorem line_dyadic {S : Set ℝ} (he : SmallE S) (d : ℝ) :
    ∃ Z : Set ℝ, #Z < 𝔠 ∧ ∀ x ∉ Z, x ∈ S → x + d ∈ S →
      ∀ n k : ℕ, k ≤ 2 ^ n → x + (k : ℝ) / 2 ^ n * d ∈ S := by
  obtain ⟨Z, hz, hm⟩ := line_midpoints he d
  refine ⟨Z, hz, ?_⟩
  intro x hx h₀ h₁ n k hk
  simpa using dyadic (hm x hx) (by simpa using h₀) (by simpa using h₁) n k hk

def Dangerous (S : Set ℝ) (d : ℝ) : Prop :=
  ∃ n k : ℕ, 0 < k ∧ k ≤ 2 ^ n ∧ (k : ℝ) / 2 ^ n * d ∈ S

theorem small_overlap {S : Set ℝ} (hs : SumFree S) (he : SmallE S) {d : ℝ}
    (hd : Dangerous S d) :
    #({x : ℝ | x ∈ S ∧ x + d ∈ S} : Set ℝ) < 𝔠 := by
  obtain ⟨n, k, -, hk, hkd⟩ := hd
  obtain ⟨Z, hz, h⟩ := line_dyadic he d
  suffices {x : ℝ | x ∈ S ∧ x + d ∈ S} ⊆ Z from
    (mk_subtype_mono this).trans_lt hz
  rintro x ⟨hx, hxd⟩
  by_contra hx'
  exact hs x hx _ hkd (h x hx' hx hxd n k hk)

end E949

/-!
# The eight-slope affine-cover ideal

A piece has an affine image consisting of individually admissible points,
with all good subsets of that image bounded in cardinality. A single
cardinal controls both the number of pieces and all these bounds.
This file proves the closure laws and the rank-sensitive shift lemma.
-/
open Cardinal Set
open scoped Pointwise

namespace E949.Affine

/-- Only these slopes are permitted in a cover. -/
def Allowed (p : ℝ) : Prop :=
  p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 8 ∨ p = 16 ∨ p = 32 ∨ p = 64

def Safe (S : Set ℝ) (y : ℝ) : Prop := y ∉ S ∧ y + y ∉ S

def Piece (S : Set ℝ) (c : Cardinal.{0}) (X : Set ℝ) : Prop :=
  ∃ p b : ℝ, Allowed p ∧ (∀ x ∈ X, Safe S (p * x + b)) ∧
    BoundedAt S ((fun x ↦ p * x + b) '' X) c

def CoverAt (S : Set ℝ) (c : Cardinal.{0}) (X : Set ℝ) : Prop :=
  ∃ C : Set (Set ℝ), #C ≤ c ∧ (∀ B ∈ C, Piece S c B) ∧ X ⊆ ⋃₀ C

def Covered (S X : Set ℝ) : Prop :=
  ∃ c : Cardinal.{0}, ℵ₀ ≤ c ∧ c < 𝔠 ∧ CoverAt S c X

def Positive (S X : Set ℝ) : Prop := ¬ Covered S X

structure Counter (S : Set ℝ) : Prop where
  sf : SumFree S
  sing : (𝔠 : Cardinal.{0}).IsSingular
  no : ¬ Attained S

variable {S X Y : Set ℝ} {b c : Cardinal.{0}}

theorem Counter.small (ctx : Counter S) (A : Set ℝ) (ha : Good S A) : #A < 𝔠 := by
  have hu : #A ≤ 𝔠 := by rw [← mk_real]; exact mk_set_le _
  exact lt_of_le_of_ne hu fun he ↦ ctx.no ⟨A, ha.1, he, ha.2⟩

theorem Counter.has_point (ctx : Counter S) : S.Nonempty := by
  by_contra! he
  exact ctx.no ⟨univ, by simp [he], by simp [mk_real], by simp [he]⟩

theorem Piece.raise (h : Piece S b X) (hbc : b ≤ c) : Piece S c X := by
  obtain ⟨p, a, hp, hsafe, hb⟩ := h
  exact ⟨p, a, hp, hsafe, fun A ha hA ↦ (hb A ha hA).trans hbc⟩

theorem CoverAt.raise (h : CoverAt S b X) (hbc : b ≤ c) : CoverAt S c X := by
  obtain ⟨C, hc, hh, hs⟩ := h
  exact ⟨C, hc.trans hbc, fun B hB ↦ (hh B hB).raise hbc, hs⟩

theorem CoverAt.mono (h : CoverAt S c X) (hy : Y ⊆ X) : CoverAt S c Y := by
  obtain ⟨C, hc, hh, hs⟩ := h
  exact ⟨C, hc, hh, hy.trans hs⟩

theorem Covered.mono (h : Covered S X) (hy : Y ⊆ X) : Covered S Y := by
  obtain ⟨c, hi, hc, hh⟩ := h
  exact ⟨c, hi, hc, hh.mono hy⟩

theorem CoverAt.union (hx : CoverAt S c X) (hy : CoverAt S c Y) (hi : ℵ₀ ≤ c) :
    CoverAt S c (X ∪ Y) := by
  obtain ⟨C, hc, hC, hs⟩ := hx
  obtain ⟨D, hd, hD, ht⟩ := hy
  refine ⟨C ∪ D, (mk_union_le _ _).trans (add_le_of_le hi hc hd), ?_, ?_⟩
  · rintro B (hb | hb)
    · exact hC B hb
    · exact hD B hb
  · rw [sUnion_union]
    exact union_subset_union hs ht

theorem Covered.union (hx : Covered S X) (hy : Covered S Y) : Covered S (X ∪ Y) := by
  obtain ⟨a, ha, ha', hx⟩ := hx
  obtain ⟨b, hb, hb', hy⟩ := hy
  have hi := ha.trans (le_max_left a b)
  exact ⟨_, hi, max_lt ha' hb', (hx.raise (le_max_left _ _)).union
    (hy.raise (le_max_right _ _)) hi⟩

theorem CoverAt.from_piece (h : Piece S c X) (hi : ℵ₀ ≤ c) : CoverAt S c X := by
  refine ⟨{X}, ?_, ?_, ?_⟩
  · simpa using (one_lt_aleph0.le.trans hi)
  · simpa using h
  · simp

/-- Neither the index size nor the bound on each piece can be dropped. -/
theorem CoverAt.indexed {ι : Type} (hi : ℵ₀ ≤ c) (hj : #ι ≤ c)
    (T : ι → Set ℝ) (h : ∀ i, CoverAt S c (T i)) :
    CoverAt S c (⋃ i, T i) := by
  choose C hc hh hs using h
  refine ⟨⋃ i, C i, (mk_iUnion_le C).trans
    (mul_le_of_le hi hj (ciSup_le' hc)), ?_, ?_⟩
  · intro B hb
    obtain ⟨i, hi'⟩ := mem_iUnion.mp hb
    exact hh i B hi'
  · intro x hx
    obtain ⟨i, hi'⟩ := mem_iUnion.mp hx
    obtain ⟨B, hb, hxb⟩ := hs i hi'
    exact ⟨B, mem_iUnion.mpr ⟨i, hb⟩, hxb⟩

theorem small_covered (hs : SumFree S) (hx : #X < 𝔠) : Covered S X := by
  let c := max ℵ₀ (#X)
  have hi : ℵ₀ ≤ c := le_max_left _ _
  have h1 : 1 ≤ c := one_lt_aleph0.le.trans hi
  refine ⟨c, hi, max_lt aleph0_lt_continuum hx, ?_⟩
  have h : ∀ x : X, CoverAt S c ({(x : ℝ)} : Set ℝ) := by
    intro x
    apply CoverAt.from_piece _ hi
    refine ⟨1, -x, Or.inl rfl, ?_, ?_⟩
    · simp [Safe, zero_notMem hs]
    · intro A ha _
      exact (mk_subtype_mono ha).trans (mk_image_le.trans (by simpa using h1))
  refine (CoverAt.indexed hi (le_max_right _ _) _ h).mono ?_
  intro x hxx
  exact mem_iUnion.mpr ⟨⟨x, hxx⟩, rfl⟩

theorem Positive.nonempty (h : Positive S X) (hs : SumFree S) : X.Nonempty := by
  by_contra! he
  apply h
  apply small_covered hs
  simpa [he] using (aleph0_pos.trans aleph0_lt_continuum : (0 : Cardinal.{0}) < 𝔠)

theorem Positive.split (hx : Positive S X) (P : ℝ → Prop) :
    Positive S {x ∈ X | P x} ∨ Positive S {x ∈ X | ¬ P x} := by
  classical
  by_contra! hn
  have h₁ : Covered S {x ∈ X | P x} := not_not.mp hn.1
  have h₂ : Covered S {x ∈ X | ¬ P x} := not_not.mp hn.2
  refine hx ((h₁.union h₂).mono ?_)
  intro x hx
  exact (em (P x)).imp (fun hp ↦ ⟨hx, hp⟩) (fun hp ↦ ⟨hx, hp⟩)

theorem fixed_shift (ctx : Counter S) (hx : Positive S X) {p m : ℝ}
    (hp : Allowed p) (hgood : ∀ x ∈ X, Safe S (p * (x + m))) :
    ∃ z ∈ X, Positive S {x ∈ X | p * (x + m) + p * (z + m) ∈ S} := by
  classical
  let Q : ℝ → ℝ := fun x ↦ p * (x + m)
  let T := Q '' X
  let U : ℝ → Set ℝ := fun a ↦ {x ∈ X | Q x + a ∈ S}
  by_contra hn
  have hcov : ∀ a ∈ T, Covered S (U a) := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra h
    exact hn ⟨z, hz, h⟩
  have hcap : ∀ a : ℝ, ∃ c < (𝔠 : Cardinal.{0}), a ∈ T → CoverAt S c (U a) := by
    intro a
    by_cases ha : a ∈ T
    · obtain ⟨c, -, hc, h⟩ := hcov a ha
      exact ⟨c, hc, fun _ ↦ h⟩
    · exact ⟨0, ctx.sing.pos, fun h ↦ (ha h).elim⟩
  choose r hr hcap' using hcap
  obtain ⟨A, ha, -, ρ, hρ, hA, hrA, hb⟩ := uniform_hitting ctx.sing S T
    (fun B _ ↦ ctx.small B) r (fun x _ ↦ hr x)
  let c := max ℵ₀ ρ
  have hi : ℵ₀ ≤ c := le_max_left _ _
  have hle : ρ ≤ c := le_max_right _ _
  let V := ⋃ a : A, U a
  have hv : CoverAt S c V := by
    refine CoverAt.indexed hi (hA.trans hle) (fun a : A ↦ U a) ?_
    intro a
    exact (hcap' a (ha a.2)).raise ((hrA a a.2).trans hle)
  have hrem : Piece S c (X \ V) := by
    refine ⟨p, p * m, hp, ?_, ?_⟩
    · intro x h
      rw [← mul_add]
      exact hgood x h.1
    · intro B hB hg
      refine (hb B ?_ hg).trans hle
      intro y hy
      obtain ⟨x, ⟨hxx, hnot⟩, rfl⟩ := hB hy
      change p * x + p * m ∈ Avoid S T A
      rw [← mul_add]
      refine ⟨⟨x, hxx, rfl⟩, ?_⟩
      intro a haa hsum
      exact hnot (mem_iUnion.mpr ⟨⟨a, haa⟩, hxx, (by change Q x + a ∈ S; rw [add_comm]; exact hsum)⟩)
  apply hx
  refine ⟨c, hi, max_lt aleph0_lt_continuum hρ,
    (hv.union (CoverAt.from_piece hrem hi) hi).mono ?_⟩
  intro x hxx
  rcases em (x ∈ V) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hxx, h⟩

end E949.Affine

/-!
# Affine constraints on positive domains

This file carries out the fixed-shift alternative and dyadic slope
comparison. All simultaneous constraints hold on a common positive
subset; no assertion about infinite intersections is made.
-/
open Cardinal Set
open scoped Pointwise

namespace E949.Affine

def P (S X : Set ℝ) (p m : ℝ) : Prop := ∀ x ∈ X, p * (x + m) ∈ S

/-- q is p times a positive dyadic fraction at most one. -/
def Ratio (p q : ℝ) : Prop :=
  ∃ n k : ℕ, 0 < k ∧ k ≤ 2 ^ n ∧ (k : ℝ) / 2 ^ n * p = q

def PowerAtLeast (p : ℝ) (m : ℕ) : Prop :=
  ∃ n : ℕ, p = (2 : ℝ) ^ n ∧ m ≤ 2 ^ n

variable {S X Y : Set ℝ} {p q u v m : ℝ}

theorem Allowed.nonzero (hp : Allowed p) : p ≠ 0 := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem P.restrict (h : P S X p m) (hy : Y ⊆ X) : P S Y p m :=
  fun x hx ↦ h x (hy hx)

theorem alternatives (ctx : Counter S) (hx : Positive S X) (hp : Allowed p) (m : ℝ) :
    ∃ Y ⊆ X, Positive S Y ∧
      (P S Y p m ∨ P S Y (2 * p) m ∨ ∃ z ∈ X, P S Y p (2 * m + z)) := by
  rcases hx.split (fun x ↦ p * (x + m) ∈ S) with h | h
  · exact ⟨_, by exact fun _ h ↦ h.1, h, .inl (fun _ h ↦ h.2)⟩
  rcases h.split (fun x ↦ 2 * p * (x + m) ∈ S) with h' | h'
  · exact ⟨_, by exact fun _ h ↦ h.1.1, h', .inr (.inl (fun _ h ↦ h.2))⟩
  obtain ⟨z, hz, hh⟩ := fixed_shift ctx h' (m := m) hp (by
    intro x hxx
    refine ⟨hxx.1.2, ?_⟩
    rw [show p * (x + m) + p * (x + m) = 2 * p * (x + m) by ring]
    exact hxx.2)
  refine ⟨_, by exact fun _ h ↦ h.1.1.1, hh, .inr (.inr ⟨z, hz.1.1, ?_⟩)⟩
  intro x hxx
  rw [show p * (x + (2 * m + z)) = p * (x + m) + p * (z + m) by ring]
  exact hxx.2

theorem impose (ctx : Counter S) (hx : Positive S X) (hp : Allowed p) :
    ∃ Y ⊆ X, Positive S Y ∧ ∃ L w, (L = p ∨ L = 2 * p) ∧ P S Y L w := by
  obtain ⟨Y, hy, hY, h⟩ := alternatives ctx hx hp 0
  rcases h with h | h | ⟨z, -, h⟩
  · exact ⟨Y, hy, hY, p, _, .inl rfl, h⟩
  · exact ⟨Y, hy, hY, 2 * p, _, .inr rfl, h⟩
  · exact ⟨Y, hy, hY, p, _, .inl rfl, h⟩

/-- Translation of the affine coordinate has no effect on injectivity. -/
theorem slope_injective (hp : p ≠ 0) (m : ℝ) :
    Function.Injective (fun x : ℝ ↦ p * (x + m)) := by
  intro x y he
  exact add_right_cancel (mul_left_cancel₀ hp he)

/-- Equal slopes allow the midpoint constraint after removing a small set. -/
theorem interpolate (ctx : Counter S) (hx : Positive S X) (hp : p ≠ 0)
    (hu : P S X p u) (hv : P S X p v) :
    ∃ Y ⊆ X, Positive S Y ∧ P S Y p ((u + v) / 2) := by
  rcases hx.split (fun x ↦ p * (x + (u + v) / 2) ∈ S) with h | h
  · exact ⟨_, by exact fun _ h ↦ h.1, h, fun _ h ↦ h.2⟩
  exfalso
  apply h
  apply small_covered ctx.sf
  let f : ℝ → ℝ := fun x ↦ p * (x + (u + v) / 2)
  let B := {x ∈ X | p * (x + (u + v) / 2) ∉ S}
  have hb : f '' B ⊆ E S (p * (v - u) / 2) := by
    rintro _ ⟨x, ⟨hxx, hn⟩, rfl⟩
    refine ⟨?_, ?_, hn⟩
    · rw [show f x - p * (v - u) / 2 = p * (x + u) by dsimp [f]; ring]
      exact hu x hxx
    · rw [show f x + p * (v - u) / 2 = p * (x + v) by dsimp [f]; ring]
      exact hv x hxx
  have hinj : Function.Injective f := slope_injective hp _
  exact (mk_image_eq hinj).symm.trans_lt
    ((mk_subtype_mono hb).trans_lt (smallE_of_not_attained ctx.sf ctx.no _))

/-- The direction of subtraction is deliberate; S need not be symmetric. -/
theorem excludes_ratio (ctx : Counter S) (hx : Positive S X) (hp : p ≠ 0)
    (hu : P S X p u) (hv : P S X p v) (hr : Ratio p q) :
    q * (u - v) ∉ S := by
  intro he
  obtain ⟨n, k, hk, hn, hmul⟩ := hr
  have hd : Dangerous S (p * (u - v)) :=
    ⟨n, k, hk, hn, by rw [← mul_assoc, hmul]; exact he⟩
  have hsmall := small_overlap ctx.sf (smallE_of_not_attained ctx.sf ctx.no) hd
  have sub : (fun x ↦ p * (x + v)) '' X ⊆ {y : ℝ | y ∈ S ∧ y + p * (u - v) ∈ S} := by
    rintro _ ⟨x, hxx, rfl⟩
    refine ⟨hv x hxx, ?_⟩
    change p * (x + v) + p * (u - v) ∈ S
    rw [show p * (x + v) + p * (u - v) = p * (x + u) by ring]
    exact hu x hxx
  apply hx
  exact small_covered ctx.sf ((mk_image_eq (slope_injective hp v)).symm.trans_lt
    ((mk_subtype_mono sub).trans_lt hsmall))

/-- When the offset difference excludes slope q, the shifted alternative
cannot occur: its offset minus u is exactly z+v. -/
theorem compare_of_exclusion (ctx : Counter S) (hx : Positive S X) (hp : Allowed p)
    (hu : P S X p u) (hv : P S X q v)
    (hban : ∀ Y : Set ℝ, Positive S Y → ∀ b c, P S Y p b → P S Y p c → q * (b - c) ∉ S) :
    ∃ Y ⊆ X, Positive S Y ∧ ∃ K, (K = p ∨ K = 2 * p) ∧ P S Y K ((u + v) / 2) := by
  obtain ⟨Y, hy, hY, h⟩ := alternatives ctx hx hp ((u + v) / 2)
  rcases h with h | h | ⟨z, hz, h⟩
  · exact ⟨Y, hy, hY, p, .inl rfl, h⟩
  · exact ⟨Y, hy, hY, 2 * p, .inr rfl, h⟩
  · exfalso
    apply hban Y hY _ _ h (hu.restrict hy)
    rw [show 2 * ((u + v) / 2) + z - u = z + v by ring]
    exact hv _ hz

theorem compare_dyadic (ctx : Counter S) (hx : Positive S X) (hp : Allowed p)
    (hu : P S X p u) (hv : P S X q v) (hr : Ratio p q) :
    ∃ Y ⊆ X, Positive S Y ∧ ∃ K, (K = p ∨ K = 2 * p) ∧ P S Y K ((u + v) / 2) :=
  compare_of_exclusion ctx hx hp hu hv
    (fun _ hY _ _ hb hc ↦ excludes_ratio ctx hY hp.nonzero hb hc hr)

theorem PowerAtLeast.nonzero {m : ℕ} (h : PowerAtLeast p m) : p ≠ 0 := by
  obtain ⟨n, rfl, -⟩ := h
  positivity

theorem PowerAtLeast.ratio {m k : ℕ} (h : PowerAtLeast p m)
    (hk : 0 < k) (hkm : k ≤ m) : Ratio p (k : ℝ) := by
  obtain ⟨n, rfl, hmn⟩ := h
  exact ⟨n, k, hk, hkm.trans hmn, div_mul_cancel₀ _ (by positivity)⟩

theorem PowerAtLeast.next {m : ℕ} (h : PowerAtLeast p m)
    (he : q = p ∨ q = 2 * p) : PowerAtLeast q m := by
  rcases he with rfl | rfl
  · exact h
  · obtain ⟨n, rfl, hn⟩ := h
    refine ⟨n + 1, ?_, ?_⟩
    · rw [pow_succ, mul_comm]
    · rw [pow_succ]; omega

end E949.Affine

/-!
# Amplification by three offsets

Three simultaneous constraints at equally spaced offsets force two of
the three auxiliary outputs to have the same slope. This lets us compare
slope 1 with any positive integer up to 5, not just dyadic contractions.
-/
open Cardinal Set
open scoped Pointwise

namespace E949.Affine

variable {S X Y : Set ℝ} {p q u v w L : ℝ}

theorem impose_power (ctx : Counter S) (hx : Positive S X) {m : ℕ}
    (hp : Allowed p) (hp' : Allowed (2 * p)) (hl : PowerAtLeast p m) :
    ∃ Y ⊆ X, Positive S Y ∧ ∃ L w, Allowed L ∧ PowerAtLeast L m ∧ P S Y L w := by
  obtain ⟨Y, hy, hY, L, w, hk, h⟩ := impose ctx hx hp
  refine ⟨Y, hy, hY, L, w, ?_, hl.next hk, h⟩
  rcases hk with rfl | rfl
  · exact hp
  · exact hp'

private theorem collide {a b c : ℝ} (ha : a = L ∨ a = 2 * L)
    (hb : b = L ∨ b = 2 * L) (hc : c = L ∨ c = 2 * L) :
    a = b ∨ b = c ∨ a = c := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> simp

/-- When the three comparison outputs have been selected, a collision
at separation one or two excludes the desired multiple of u-v. -/
theorem scaled_collision (ctx : Counter S) (hx : Positive S X) {m k : ℕ}
    (hk : 0 < k) (hkm : 4 * k ≤ m) (hl : PowerAtLeast L m)
    {a b c : ℝ} (ha : a = L ∨ a = 2 * L)
    (hb : b = L ∨ b = 2 * L) (hc : c = L ∨ c = 2 * L)
    (h₀ : P S X a ((w + u) / 2))
    (h₁ : P S X b ((w + (u + v) / 2) / 2))
    (h₂ : P S X c ((w + v) / 2)) :
    (k : ℝ) * (u - v) ∉ S := by
  rcases collide ha hb hc with e | e | e
  · subst b
    have ht := excludes_ratio ctx hx (hl.next ha).nonzero h₀ h₁
      ((hl.next ha).ratio (k := 4 * k) (by omega) hkm)
    convert ht using 2
    push_cast; ring
  · subst c
    have ht := excludes_ratio ctx hx (hl.next hb).nonzero h₁ h₂
      ((hl.next hb).ratio (k := 4 * k) (by omega) hkm)
    convert ht using 2
    push_cast; ring
  · subst c
    have ht := excludes_ratio ctx hx (hl.next ha).nonzero h₀ h₂
      ((hl.next ha).ratio (k := 2 * k) (by omega) (by omega))
    convert ht using 2
    push_cast; ring

/-- The input slopes may differ, provided each is a dyadic contraction
of the common auxiliary slope. -/
theorem three_offsets (ctx : Counter S) (hx : Positive S X) {m k : ℕ}
    (hk : 0 < k) (hkm : 4 * k ≤ m) (hl : PowerAtLeast L m)
    (hL : Allowed L) (hw : P S X L w)
    {a b c : ℝ} (h₀ : P S X a u) (h₁ : P S X b ((u + v) / 2)) (h₂ : P S X c v)
    (ha : Ratio L a) (hb : Ratio L b) (hc : Ratio L c) :
    (k : ℝ) * (u - v) ∉ S := by
  obtain ⟨Y, hy, hY, K, hk₀, hK⟩ := compare_dyadic ctx hx hL hw h₀ ha
  obtain ⟨Z, hz, hZ, M, hk₁, hM⟩ := compare_dyadic ctx hY hL
    (hw.restrict hy) (h₁.restrict hy) hb
  obtain ⟨T, ht, hT, N, hk₂, hN⟩ := compare_dyadic ctx hZ hL
    (hw.restrict (hz.trans hy)) (h₂.restrict (hz.trans hy)) hc
  exact scaled_collision ctx hT hk hkm hl hk₀ hk₁ hk₂
    (hK.restrict (ht.trans hz)) (hM.restrict ht) hN

/-- A common slope of one excludes five positive integer multiples. -/
theorem excludes_five (ctx : Counter S) (hx : Positive S X) {k : ℕ}
    (hk : 0 < k) (hk' : k ≤ 5) (hu : P S X 1 u) (hv : P S X 1 v) :
    (k : ℝ) * (u - v) ∉ S := by
  obtain ⟨Y, hy, hY, hmid⟩ := interpolate ctx hx one_ne_zero hu hv
  obtain ⟨Z, hz, hZ, L, w, hL, hl, hw⟩ := impose_power ctx hY
    (p := 32) (m := 20) (by norm_num [Allowed]) (by norm_num [Allowed])
    ⟨5, by norm_num, by norm_num⟩
  have h1 : Ratio L 1 := by simpa using hl.ratio (k := 1) (by decide) (by decide)
  exact three_offsets ctx hZ hk (by omega) hl hL hw
    (hu.restrict (hz.trans hy)) (hmid.restrict hz) (hv.restrict (hz.trans hy)) h1 h1 h1

theorem compare_five (ctx : Counter S) (hx : Positive S X) {k : ℕ}
    (hk : 0 < k) (hk' : k ≤ 5) (hu : P S X 1 u) (hv : P S X (k : ℝ) v) :
    ∃ Y ⊆ X, Positive S Y ∧ ∃ K, (K = 1 ∨ K = 2 * 1) ∧ P S Y K ((u + v) / 2) :=
  compare_of_exclusion ctx hx (.inl rfl) hu hv
    (fun _ hY _ _ h₁ h₂ ↦ excludes_five ctx hY hk hk' h₁ h₂)

/-- A unit slope and a slope k, 1 ≤ k ≤ 5, forbid membership of the
difference of their offsets in the indicated orientation. -/
theorem exclude_cross (ctx : Counter S) (hx : Positive S X) {k : ℕ}
    (hk : 0 < k) (hk' : k ≤ 5) (hu : P S X 1 u) (hv : P S X (k : ℝ) v) :
    v - u ∉ S := by
  obtain ⟨Y, hy, hY, K, hK, hmid⟩ := compare_five ctx hx hk hk' hu hv
  obtain ⟨Z, hz, hZ, L, w, hL, hl, hw⟩ := impose_power ctx hY
    (p := 8) (m := 8) (by norm_num [Allowed]) (by norm_num [Allowed])
    ⟨3, by norm_num, by norm_num⟩
  have h1 : Ratio L 1 := by simpa using hl.ratio (k := 1) (by decide) (by decide)
  have hr : Ratio L K := by
    rcases hK with rfl | rfl
    · exact h1
    · simpa using hl.ratio (k := 2) (by decide) (by decide)
  rw [add_comm u v] at hmid
  have h := three_offsets ctx hZ (k := 1) (by decide) (by decide) hl hL hw
    (hv.restrict (hz.trans hy)) (hmid.restrict hz) (hu.restrict (hz.trans hy))
    (hl.ratio hk (by omega)) hr h1
  simpa using h

end E949.Affine

/-!
# A necessary eight-slope affine cover at singular continuum

This is a formal proof of the real-line theorem in `notes/affine-cover.md`.
It uses the scale comparison idea of 1337isnot1337's PAIR-DIFFERENCES
and the singular-block method of Dominik-O22. The argument below obtains
a slope-one constraint directly, without the preliminary spanning argument.

The conclusion is only necessary for a counterexample. A uniform bound on
good subsets of a piece is not a bound on the size of that piece.
-/
open Cardinal Set
open scoped Pointwise

namespace E949.Affine

variable {S X : Set ℝ} {m : ℝ}

/-- Whenever a positive domain exists, some positive subdomain has a
unit-slope constraint. Sum-freeness rules out two doubled constraints
that differ by a fixed element of S. -/
theorem force_unit (ctx : Counter S) (hx : Positive S X) :
    ∃ Y ⊆ X, Positive S Y ∧ ∃ u : ℝ, P S Y 1 u := by
  obtain ⟨Y, hy, hY, h⟩ := alternatives ctx hx (p := 1) (Or.inl rfl) 0
  rcases h with h | h | ⟨z, -, h⟩
  · exact ⟨Y, hy, hY, _, h⟩
  · obtain ⟨s, hs⟩ := ctx.has_point
    obtain ⟨Z, hz, hZ, h'⟩ := alternatives ctx hY (p := 1) (Or.inl rfl) (s / 2)
    rcases h' with h' | h' | ⟨z, -, h'⟩
    · exact ⟨Z, hz.trans hy, hZ, _, h'⟩
    · obtain ⟨x, hxx⟩ := hZ.nonempty ctx.sf
      exfalso
      apply ctx.sf _ (h x (hz hxx)) _ hs
      rw [show 2 * 1 * (x + 0) + s = 2 * 1 * (x + s / 2) by ring]
      exact h' x hxx
    · exact ⟨Z, hz.trans hy, hZ, _, h'⟩
  · exact ⟨Y, hy, hY, _, h⟩

/-- If neither 2 nor 3 gives an individually admissible point, 5 does. -/
theorem safe_five {s : ℝ} (hs : SumFree S) (h : s ∈ S)
    (h₂ : ¬ Safe S (2 * s)) (h₃ : ¬ Safe S (3 * s)) : Safe S (5 * s) := by
  have hn₂ : 2 * s ∉ S := by rw [two_mul]; exact hs _ h _ h
  have h₄ : 4 * s ∈ S := by
    by_contra h'
    apply h₂
    exact ⟨hn₂, by rw [show 2 * s + 2 * s = 4 * s by ring]; exact h'⟩
  have hn₃ : 3 * s ∉ S := by
    intro h'
    apply hs _ h _ h'
    rw [show s + 3 * s = 4 * s by ring]
    exact h₄
  have h₆ : 6 * s ∈ S := by
    by_contra h'
    apply h₃
    exact ⟨hn₃, by rw [show 3 * s + 3 * s = 6 * s by ring]; exact h'⟩
  refine ⟨?_, ?_⟩
  · rw [show 5 * s = s + 4 * s by ring]
    exact hs _ h _ h₄
  · rw [show 5 * s + 5 * s = 4 * s + 6 * s by ring]
    exact hs _ h₄ _ h₆

theorem select_safe (ctx : Counter S) (hx : Positive S X) (h : P S X 1 m) :
    ∃ Y ⊆ X, Positive S Y ∧ ∃ k : ℕ, 0 < k ∧ k ≤ 5 ∧ Allowed (k : ℝ) ∧
      ∀ x ∈ Y, Safe S ((k : ℝ) * (x + m)) := by
  rcases hx.split (fun x ↦ Safe S (2 * (x + m))) with h₂ | h₂
  · refine ⟨_, by exact fun _ hh ↦ hh.1, h₂, 2, by decide, by decide, by norm_num [Allowed], ?_⟩
    intro x hh
    simpa using hh.2
  rcases h₂.split (fun x ↦ Safe S (3 * (x + m))) with h₃ | h₃
  · refine ⟨_, by exact fun _ hh ↦ hh.1.1, h₃, 3, by decide, by decide, by norm_num [Allowed], ?_⟩
    intro x hh
    simpa using hh.2
  refine ⟨_, by exact fun _ hh ↦ hh.1.1, h₃, 5, by decide, by decide, by norm_num [Allowed], ?_⟩
  intro x hh
  have hs : x + m ∈ S := by simpa using h x hh.1.1
  simpa using safe_five ctx.sf hs hh.1.2 hh.2

theorem no_positive (ctx : Counter S) (hx : Positive S X) : False := by
  obtain ⟨Y, -, hY, u, hu⟩ := force_unit ctx hx
  obtain ⟨Z, hz, hZ, k, hk, hk', hp, hs⟩ := select_safe ctx hY hu
  obtain ⟨z, hzz, hT⟩ := fixed_shift ctx hZ hp hs
  let T := {x ∈ Z | (k : ℝ) * (x + u) + (k : ℝ) * (z + u) ∈ S}
  have ht : T ⊆ Z := fun _ hh ↦ hh.1
  have hq : P S T (k : ℝ) (2 * u + z) := by
    intro x hh
    rw [show (k : ℝ) * (x + (2 * u + z)) =
      (k : ℝ) * (x + u) + (k : ℝ) * (z + u) by ring]
    exact hh.2
  apply exclude_cross ctx hT hk hk' (hu.restrict (ht.trans hz)) hq
  rw [show 2 * u + z - u = z + u by ring]
  simpa using hu z (hz hzz)

/-- The eight-slope covering theorem for the real line. -/
theorem necessary_cover (hs : SumFree S) (hk : (𝔠 : Cardinal.{0}).IsSingular)
    (hn : ¬ Attained S) : Covered S Set.univ := by
  by_contra h
  exact no_positive ⟨hs, hk, hn⟩ h

/-- Explicit form, with one cardinal for the cover and every independent
subset of every affine image. -/
theorem necessary_cover_explicit (hs : SumFree S) (hk : (𝔠 : Cardinal.{0}).IsSingular)
    (hn : ¬ Attained S) :
    ∃ τ : Cardinal.{0}, ℵ₀ ≤ τ ∧ τ < 𝔠 ∧
      ∃ C : Set (Set ℝ), #C ≤ τ ∧ ⋃₀ C = Set.univ ∧
      ∀ B ∈ C, ∃ p b : ℝ, Allowed p ∧
        (∀ x ∈ B, p * x + b ∉ S ∧ 2 * (p * x + b) ∉ S) ∧
        ∀ A ⊆ (fun x ↦ p * x + b) '' B, A ⊆ Sᶜ → A + A ⊆ Sᶜ → #A ≤ τ := by
  obtain ⟨τ, hi, ht, C, hc, hh, hu⟩ := necessary_cover hs hk hn
  refine ⟨τ, hi, ht, C, hc, Subset.antisymm (subset_univ _) hu, ?_⟩
  intro B hb
  obtain ⟨p, b, hp, hs', hbound⟩ := hh B hb
  refine ⟨p, b, hp, ?_, fun A hA h₁ h₂ ↦ hbound A hA ⟨h₁, h₂⟩⟩
  intro x hx
  rw [two_mul]
  exact hs' x hx

end E949.Affine

/-!
# Erdős 949 at a regular continuum

The regular-cardinal result is due to Dominik-O22; see
https://github.com/Dominik-O22/erdos949-regular/blob/5af72c59bdfd7ffc9d4456bb90699fb93e0ef9c6/docs/zfc.md .
We give a separate Lean argument using dyadic slope comparison and three
equally spaced offsets, with the 2, 3, 5 eligibility test. The scale method
also appears in the pair-difference notes of Davis and collaborators
(1337isnot1337, PAIR-DIFFERENCES.md, §§4–5):
https://github.com/1337isnot1337/solved-conjectures/blob/d4cdca6f6bc931bab1eb0ff5ad406ff65bf37253/research/erdos-949-sum-free-avoidance/PAIR-DIFFERENCES.md .

Here a large domain is simply one of size continuum. Only the neighbor
lemma uses regularity: a maximal independent set and its neighborhoods
cover the eligible vertices. The later comparisons use only finite
thinning and the fixed-direction bounds of Erdos949Dyadic.
-/

open Set Cardinal
open scoped Pointwise

namespace E949.Regular

open E949.Affine

variable {S X Y : Set ℝ} {p q u v : ℝ}

def Large (X : Set ℝ) : Prop := 𝔠 ≤ #X

lemma Large.halve (h : Large X) (f : ℝ → Prop) :
    Large {x ∈ X | f x} ∨ Large {x ∈ X | ¬ f x} := by
  by_contra! hn
  have sub : X ⊆ {x ∈ X | f x} ∪ {x ∈ X | ¬ f x} := by
    intro x hx
    exact (em (f x)).imp (fun t ↦ ⟨hx, t⟩) (fun t ↦ ⟨hx, t⟩)
  exact (not_lt_of_ge h) ((mk_subtype_mono sub).trans_lt
    ((mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_le_continuum
      (lt_of_not_ge hn.1) (lt_of_not_ge hn.2))))

lemma Large.transfer (h : Large X) {f : ℝ → ℝ} (hf : Function.Injective f)
    (hmem : ∀ x ∈ X, f x ∈ Y) : Large Y := by
  have hi : f '' X ⊆ Y := by
    rintro _ ⟨x, hx, rfl⟩
    exact hmem x hx
  exact le_trans (le_trans h (mk_image_eq hf).symm.le) (mk_subtype_mono hi)

structure Obstruction (S : Set ℝ) : Prop where
  reg : (𝔠 : Cardinal.{0}).IsRegular
  sf : SumFree S
  no : ¬ Attained S

/-- If all degrees were small, a maximal good subset of the image and
the union of its neighborhoods would both be small. -/
theorem neighbor (r : Obstruction S) (hx : Large X) {f : ℝ → ℝ}
    (hf : Function.Injective f) (hs : ∀ x ∈ X, Safe S (f x)) :
    ∃ z ∈ X, Large {x ∈ X | f x + f z ∈ S} := by
  classical
  let T := f '' X
  have small : ∀ A ⊆ T, Good S A → #A < 𝔠 := by
    intro A _ h
    have hu : #A ≤ 𝔠 := by rw [← mk_real]; exact mk_set_le _
    exact lt_of_le_of_ne hu (fun e ↦ r.no ⟨A, h.1, e, h.2⟩)
  obtain ⟨A, ha, hg, _, hmax⟩ := maximal_budget T (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ _ _ _ ↦ le_rfl) small
  let N : A → Set ℝ := fun a ↦ {x ∈ X | f x + a.val ∈ S}
  have cover : X ⊆ f ⁻¹' A ∪ ⋃ a : A, N a := by
    intro x h
    by_cases he : ∃ a : A, f x + a.val ∈ S
    · obtain ⟨a, hsum⟩ := he
      exact .inr (mem_iUnion.mpr ⟨a, h, hsum⟩)
    have hsingle : Good S {f x} := by
      refine ⟨singleton_subset_iff.mpr (hs x h).1, Set.add_subset_iff.mpr ?_⟩
      rintro _ rfl _ rfl
      exact (hs x h).2
    have hplus : Good S ({f x} ∪ A) := by
      apply good_union hsingle hg
      rintro _ rfl y hy hsum
      exact he ⟨⟨y, hy⟩, hsum⟩
    have hsub : {f x} ∪ A ⊆ T :=
      union_subset (singleton_subset_iff.mpr (mem_image_of_mem f h)) ha
    exact .inl (hmax _ hsub hplus (fun _ _ ↦ le_rfl) subset_union_right
      (Or.inl (mem_singleton _)))
  by_contra hn
  have hc := small A ha hg
  have hc' : #(f ⁻¹' A) < 𝔠 := by
    have hsub : f '' (f ⁻¹' A) ⊆ A := image_preimage_subset f A
    exact (mk_image_eq hf).symm.trans_lt ((mk_subtype_mono hsub).trans_lt hc)
  have hd : #(⋃ a : A, N a) < 𝔠 := by
    apply small_union (by rw [r.reg.cof_ord]; exact hc)
    intro a
    obtain ⟨z, hz, he⟩ := ha a.property
    apply lt_of_not_ge
    intro h
    apply hn
    refine ⟨z, hz, ?_⟩
    rw [he]
    exact h
  exact not_lt_of_ge hx ((mk_subtype_mono cover).trans_lt
    ((mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_le_continuum hc' hd)))

/-- The shifted output remembers an actual member of the original domain. -/
lemma branch (r : Obstruction S) (hx : Large X) (hp : p ≠ 0) (m : ℝ) :
    ∃ Y ⊆ X, Large Y ∧
      (P S Y p m ∨ P S Y (2 * p) m ∨ ∃ z ∈ X, P S Y p (2 * m + z)) := by
  let f : ℝ → ℝ := fun x ↦ p * (x + m)
  rcases hx.halve (fun x ↦ f x ∈ S) with h | h
  · exact ⟨_, by exact fun _ t ↦ t.1, h, .inl (fun _ t ↦ t.2)⟩
  rcases h.halve (fun x ↦ f x + f x ∈ S) with g | g
  · refine ⟨_, by exact fun _ t ↦ t.1.1, g, .inr (.inl ?_)⟩
    intro x t
    rw [mul_assoc, two_mul]
    exact t.2
  obtain ⟨z, hz, hy⟩ := neighbor r g (f := f) (slope_injective hp m)
    (fun _ t ↦ ⟨t.1.2, t.2⟩)
  refine ⟨_, by exact fun _ t ↦ t.1.1.1, hy, .inr (.inr ⟨z, hz.1.1, ?_⟩)⟩
  intro x t
  rw [show p * (x + (2 * m + z)) = f x + f z by dsimp [f]; ring]
  exact t.2

/-- The auxiliary scale can be a power of two as large as required. -/
lemma auxiliary (r : Obstruction S) (hx : Large X) (n : ℕ) :
    ∃ Y ⊆ X, Large Y ∧ ∃ L w, PowerAtLeast L n ∧ P S Y L w := by
  have hp : PowerAtLeast ((2 : ℝ) ^ n) n := ⟨n, rfl, Nat.lt_two_pow_self.le⟩
  obtain ⟨Y, hy, hY, h⟩ := branch r hx hp.nonzero 0
  rcases h with h | h | ⟨_, _, h⟩
  · exact ⟨Y, hy, hY, _, _, hp, h⟩
  · exact ⟨Y, hy, hY, _, _, hp.next (.inr rfl), h⟩
  · exact ⟨Y, hy, hY, _, _, hp, h⟩

lemma difference (r : Obstruction S) (hx : Large X) (hp : p ≠ 0)
    (hu : P S X p u) (hv : P S X p v) (hr : Ratio p q) : q * (u - v) ∉ S := by
  intro he
  obtain ⟨n, k, hk, hn, hmul⟩ := hr
  have hd : Dangerous S (p * (u - v)) :=
    ⟨n, k, hk, hn, by rw [← mul_assoc, hmul]; exact he⟩
  apply not_le_of_gt (small_overlap r.sf (smallE_of_not_attained r.sf r.no) hd)
  apply hx.transfer (slope_injective hp v)
  intro x h
  refine ⟨hv x h, ?_⟩
  rw [show p * (x + v) + p * (u - v) = p * (x + u) by ring]
  exact hu x h

lemma center (r : Obstruction S) (hx : Large X) (hp : p ≠ 0)
    (hu : P S X p u) (hv : P S X q v)
    (hban : ∀ {Y : Set ℝ} {b c : ℝ}, Large Y → P S Y p b → P S Y p c →
      q * (b - c) ∉ S) :
    ∃ Y ⊆ X, Large Y ∧ ∃ K, (K = p ∨ K = 2 * p) ∧ P S Y K ((u + v) / 2) := by
  obtain ⟨Y, hy, hY, h⟩ := branch r hx hp ((u + v) / 2)
  rcases h with h | h | ⟨z, hz, h⟩
  · exact ⟨Y, hy, hY, p, .inl rfl, h⟩
  · exact ⟨Y, hy, hY, 2 * p, .inr rfl, h⟩
  · exfalso
    apply hban hY h (hu.restrict hy)
    rw [show 2 * ((u + v) / 2) + z - u = z + v by ring]
    exact hv z hz

lemma dyadic_center (r : Obstruction S) (hx : Large X) (hp : p ≠ 0)
    (hu : P S X p u) (hv : P S X q v) (hr : Ratio p q) :
    ∃ Y ⊆ X, Large Y ∧ ∃ K, (K = p ∨ K = 2 * p) ∧ P S Y K ((u + v) / 2) :=
  center r hx hp hu hv (fun h h₁ h₂ ↦ difference r h hp h₁ h₂ hr)

/-- Any positive integer slope, not just one of the eight cover slopes. -/
def IntegralScale (t : ℝ) : Prop := ∃ m : ℕ, 0 < m ∧ (m : ℝ) = t

lemma unit_scale : IntegralScale 1 := ⟨1, by decide, Nat.cast_one⟩

lemma small_scale {t : ℝ} (h : t = 1 ∨ t = 2 * 1) : IntegralScale t := by
  rcases h with rfl | rfl
  · exact unit_scale
  · exact ⟨2, by decide, by norm_num⟩

/-- Three equally spaced offset constraints, at possibly different
positive integer slopes, rule out every positive integer multiple of
the total directed displacement. The auxiliary power is chosen after
the desired multiple and after the three slopes are known. -/
lemma amplify (r : Obstruction S) (hx : Large X) {a b c : ℝ}
    (ha : IntegralScale a) (hb : IntegralScale b) (hc : IntegralScale c)
    (h₀ : P S X a u) (h₁ : P S X b ((u + v) / 2)) (h₂ : P S X c v)
    {k : ℕ} (hk : 0 < k) : (k : ℝ) * (u - v) ∉ S := by
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  obtain ⟨l, hl, rfl⟩ := hc
  obtain ⟨W, hw, hW, L, w, hL, hwL⟩ := auxiliary r hx (i + j + l + 4 * k)
  obtain ⟨Y, hy, hY, A, hA, hyA⟩ := dyadic_center r hW hL.nonzero hwL
    (h₀.restrict hw) (hL.ratio hi (by omega))
  obtain ⟨Z, hz, hZ, B, hB, hzB⟩ := dyadic_center r hY hL.nonzero (hwL.restrict hy)
    (h₁.restrict (hy.trans hw)) (hL.ratio hj (by omega))
  obtain ⟨T, ht, hT, C, hC, htC⟩ := dyadic_center r hZ hL.nonzero (hwL.restrict (hz.trans hy))
    (h₂.restrict (hz.trans (hy.trans hw))) (hL.ratio hl (by omega))
  have htA := hyA.restrict (ht.trans hz)
  have htB := hzB.restrict ht
  have pair : A = B ∨ A = C ∨ B = C := by
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
      rcases hC with rfl | rfl <;> simp
  have hA' := hL.next hA
  have hB' := hL.next hB
  rcases pair with e | e | e
  · subst B
    have h := difference r hT hA'.nonzero htA htB
      (hA'.ratio (k := 4 * k) (by omega) (by omega))
    convert h using 2
    push_cast; ring
  · subst C
    have h := difference r hT hA'.nonzero htA htC
      (hA'.ratio (k := 2 * k) (by omega) (by omega))
    convert h using 2
    push_cast; ring
  · subst C
    have h := difference r hT hB'.nonzero htB htC
      (hB'.ratio (k := 4 * k) (by omega) (by omega))
    convert h using 2
    push_cast; ring

/-- At equal unit slopes, a third constraint at the midpoint can
be obtained by comparing the two endpoints directly. -/
lemma unit_difference (r : Obstruction S) (hx : Large X)
    (hu : P S X 1 u) (hv : P S X 1 v) {k : ℕ} (hk : 0 < k) :
    (k : ℝ) * (u - v) ∉ S := by
  have hr : Ratio 1 1 := ⟨0, 1, by decide, by decide, by norm_num⟩
  obtain ⟨Y, hy, hY, _, hK, hmid⟩ := dyadic_center r hx one_ne_zero hu hv hr
  exact amplify r hY unit_scale (small_scale hK) unit_scale
    (hu.restrict hy) hmid (hv.restrict hy) hk

lemma cross_difference (r : Obstruction S) (hx : Large X) {k : ℕ} (hk : 0 < k)
    (hu : P S X 1 u) (hv : P S X (k : ℝ) v) : v - u ∉ S := by
  obtain ⟨Y, hy, hY, _, hK, hmid⟩ := center r hx one_ne_zero hu hv
    (fun h h₁ h₂ ↦ unit_difference r h h₁ h₂ hk)
  rw [add_comm u v] at hmid
  have h := amplify r hY ⟨k, hk, rfl⟩ (small_scale hK) unit_scale
    (hv.restrict hy) hmid (hu.restrict hy) (k := 1) (by decide)
  simpa using h

/-- No positive integer dilation of a large subset of S can consist
entirely of eligible points. -/
lemma no_safe_dilation (r : Obstruction S) (hx : Large X) (hs : X ⊆ S)
    {k : ℕ} (hk : 0 < k) (he : ∀ x ∈ X, Safe S ((k : ℝ) * x)) : False := by
  have hn : (k : ℝ) ≠ 0 := by positivity
  obtain ⟨z, hz, hY⟩ := neighbor r hx (f := fun x ↦ (k : ℝ) * x)
    (fun _ _ h ↦ mul_left_cancel₀ hn h) he
  have h := cross_difference r hY hk (u := 0) (v := z)
    (fun x t ↦ by simpa using hs t.1)
    (fun x t ↦ by rw [mul_add]; exact t.2)
  exact h (by simpa using hs hz)

/-- The regular-continuum branch of Erdős 949, with doubles included. -/
theorem attained (hreg : (𝔠 : Cardinal.{0}).IsRegular) (hs : SumFree S) : Attained S := by
  by_contra hn
  have r : Obstruction S := ⟨hreg, hs, hn⟩
  have hu : Large (univ : Set ℝ) := by simp [Large, mk_real]
  obtain ⟨X, _, hx, L, w, hL, hw⟩ := auxiliary r hu 1
  have hS : Large S := hx.transfer (slope_injective hL.nonzero w) hw
  rcases hS.halve (fun x ↦ Safe S (2 * x)) with h₂ | h₂
  · exact no_safe_dilation r h₂ (fun _ t ↦ t.1) (k := 2) (by decide) (fun _ t ↦ by simpa using t.2)
  rcases h₂.halve (fun x ↦ Safe S (3 * x)) with h₃ | h₃
  · exact no_safe_dilation r h₃ (fun _ t ↦ t.1.1) (k := 3) (by decide) (fun _ t ↦ by simpa using t.2)
  exact no_safe_dilation r h₃ (fun _ t ↦ t.1.1) (k := 5) (by decide)
    (fun _ t ↦ by simpa using safe_five hs t.1.1 t.1.2 t.2)

/-- CH is a sufficient hypothesis, not an assumption of the library. -/
theorem attained_of_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (hs : SumFree S) : Attained S :=
  attained (by rw [ch]; exact isRegular_aleph_one) hs

end E949.Regular

/-!
# The ideal of sets with bounded good subsets

Here `Small S T` means that a *single* cardinal below the continuum bounds
the sizes of all good subsets of T.  It does not bound the size of T itself.
This is different from the affine-cover ideal in Erdos949Cover.

The key singular-cardinal point in `bad_small` is that the hitting theorem
bounds the ranks of all the chosen centres at once. Taking a supremum over
an arbitrary small hitting set instead would not be justified.
-/
open Cardinal Set
open scoped Pointwise
namespace E949.Beta

def Small (S T : Set ℝ) : Prop := ∃ c < (𝔠 : Cardinal.{0}), BoundedAt S T c

def Positive (S T : Set ℝ) : Prop := ¬ Small S T

def N (S T : Set ℝ) (x : ℝ) := {y ∈ T | x + y ∈ S}

def Bad (S T : Set ℝ) := {x ∈ T | Small S (N S T x)}

def Core (S T : Set ℝ) := T \ Bad S T

variable {S T U : Set ℝ} {c : Cardinal.{0}}

theorem Small.mono (h : Small S T) (hu : U ⊆ T) : Small S U := by
  obtain ⟨a, ha, hb⟩ := h
  exact ⟨a, ha, fun A hs ↦ hb A (hs.trans hu)⟩

theorem small_of_card (S : Set ℝ) (h : #T < 𝔠) : Small S T :=
  ⟨#T, h, fun _ hi _ ↦ mk_subtype_mono hi⟩

theorem Small.union (ht : Small S T) (hu : Small S U) : Small S (T ∪ U) := by
  obtain ⟨a, ha, hb⟩ := ht
  obtain ⟨b, hc, hd⟩ := hu
  refine ⟨a + b, add_lt_of_lt aleph0_le_continuum ha hc, ?_⟩
  intro A hi hg
  have h : A ⊆ (A ∩ T) ∪ (A ∩ U) := by
    intro x hx
    rcases hi hx with hx' | hx'
    · exact Or.inl ⟨hx, hx'⟩
    · exact Or.inr ⟨hx, hx'⟩
  exact (mk_subtype_mono h).trans ((mk_union_le _ _).trans
    (add_le_add (hb _ inter_subset_right (hg.mono inter_subset_left))
      (hd _ inter_subset_right (hg.mono inter_subset_left))))

/-- A union indexed by fewer than cf(continuum) many small sets stays small.
No uniform bound is assumed in advance. -/
theorem small_iUnion {ι : Type} (hi : #ι < (𝔠 : Cardinal.{0}).ord.cof)
    (f : ι → Set ℝ) (hf : ∀ i, Small S (f i)) : Small S (⋃ i, f i) := by
  unfold Small at hf
  choose r hr hb using hf
  refine ⟨#ι * ⨆ i, r i, mul_lt_of_lt aleph0_le_continuum
    (hi.trans_le (Ordinal.cof_ord_le _)) (iSup_lt_of_lt_cof_ord hi hr), ?_⟩
  intro A ha hg
  have h : A ⊆ ⋃ i, A ∩ f i := by
    intro x hx
    obtain ⟨i, hi'⟩ := mem_iUnion.mp (ha hx)
    exact mem_iUnion.mpr ⟨i, hx, hi'⟩
  exact (mk_subtype_mono h).trans ((mk_iUnion_le _).trans (mul_le_mul' le_rfl
    (ciSup_le' fun i ↦ (hb i _ inter_subset_right (hg.mono inter_subset_left)).trans (le_ciSup bddAbove_of_small i))))

theorem Positive.mono (h : Positive S T) (hu : T ⊆ U) : Positive S U :=
  fun hs ↦ h (hs.mono hu)

theorem Positive.remove (h : Positive S T) (hu : Small S U) : Positive S (T \ U) := by
  intro hs
  exact h ((hs.union hu).mono (by intro x hx; by_cases hu' : x ∈ U
                                  · exact Or.inr hu'
                                  · exact Or.inl ⟨hx, hu'⟩))

theorem Positive.full (h : Positive S T) : #T = 𝔠 := by
  have hle : #T ≤ 𝔠 := by rw [← mk_real]; exact mk_set_le _
  exact hle.antisymm (le_of_not_gt fun ht ↦ h (small_of_card S ht))

theorem positive_iff : Positive S T ↔
    ∀ r < (𝔠 : Cardinal.{0}), ∃ A ⊆ T, Good S A ∧ r < #A := by
  simp only [Positive, Small, BoundedAt]
  push Not
  rfl

/-- Under nonattainment the vertices with a small neighbourhood in T
themselves form a small set, even at singular continuum. -/
theorem bad_small (ctx : Affine.Counter S) (T : Set ℝ) : Small S (Bad S T) := by
  classical
  have hex : ∀ x : ℝ, ∃ r < (𝔠 : Cardinal.{0}),
      x ∈ Bad S T → BoundedAt S (N S T x) r := by
    intro x
    by_cases hx : x ∈ Bad S T
    · obtain ⟨r, hr, hb⟩ := hx.2
      exact ⟨r, hr, fun _ ↦ hb⟩
    · exact ⟨ℵ₀, aleph0_lt_continuum, fun h ↦ (hx h).elim⟩
  choose r hr hb using hex
  obtain ⟨C, hc, -, ρ, hρ, hC, hR, hB⟩ :=
    uniform_hitting ctx.sing S (Bad S T) (fun A _ ↦ ctx.small A) r (fun x _ ↦ hr x)
  refine ⟨ρ + #C * ρ, add_lt_of_lt aleph0_le_continuum hρ
    (mul_lt_of_lt aleph0_le_continuum (hC.trans_lt hρ) hρ), ?_⟩
  intro A ha hg
  have h : A ⊆ (A ∩ Avoid S (Bad S T) C) ∪ ⋃ x ∈ C, (A ∩ N S T x) := by
    intro y hy
    by_cases h' : ∀ x ∈ C, x + y ∉ S
    · exact Or.inl ⟨hy, ha hy, h'⟩
    · push Not at h'
      obtain ⟨x, hx, he⟩ := h'
      exact Or.inr (mem_biUnion hx ⟨hy, (ha hy).1, he⟩)
  refine (mk_subtype_mono h).trans ((mk_union_le _ _).trans (add_le_add
    (hB _ inter_subset_right (hg.mono inter_subset_left)) ?_))
  refine (mk_biUnion_le _ _).trans (mul_le_mul' le_rfl (ciSup_le' ?_))
  intro x
  exact (hb x.1 (hc x.2) _ inter_subset_right (hg.mono inter_subset_left)).trans (hR _ x.2)

theorem mem_core {x : ℝ} : x ∈ Core S T ↔ x ∈ T ∧ Positive S (N S T x) :=
  ⟨fun h ↦ ⟨h.1, fun hs ↦ h.2 ⟨h.1, hs⟩⟩, fun h ↦ ⟨h.1, fun hb ↦ h.2 hb.2⟩⟩

theorem Positive.core (h : Positive S T) (ctx : Affine.Counter S) :
    Positive S (Core S T) :=
  h.remove (bad_small ctx T)

/-- Removing all the bad vertices once suffices: no new bad vertices appear. -/
theorem core_idem (ctx : Affine.Counter S) (T : Set ℝ) :
    Core S (Core S T) = Core S T := by
  refine Subset.antisymm sdiff_subset ?_
  intro x hx
  refine mem_core.mpr ⟨hx, ?_⟩
  exact ((mem_core.mp hx).2.remove (bad_small ctx T)).mono
    (fun _ hy ↦ ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩)

end E949.Beta

/-!
# A three-translate test for Erdős 949

For each pair, it suffices that the triple intersection with a fixed
anchor beat the size of the single corresponding midpoint-defect fiber.
Neither a single common witness nor a bound uniform in the directions
is needed. In a counterexample every uniform-filter trace is small.
-/
open Cardinal Set
open scoped Pointwise

namespace E949

/-- Common witnesses for three translates, the first held fixed. -/
def Joint (S : Set ℝ) (a x y : ℝ) :=
  {u : ℝ | u + a ∈ S ∧ u + x ∈ S ∧ u + y ∈ S}

noncomputable def HalfShift (a : ℝ) (X : Set ℝ) : Set ℝ := (fun x : ℝ ↦ (x - a) / 2) '' X

theorem halfShift_card (a : ℝ) (X : Set ℝ) : #(HalfShift a X) = #X := by
  apply mk_image_eq
  intro x y h
  dsimp at h
  linarith

/-- A forbidden translated midpoint injects the triple intersection into
one defect fiber, including when two of the three translates coincide. -/
theorem joint_le_defect {S : Set ℝ} (hs : SumFree S) {a x y : ℝ}
    (h : (x + y) / 2 - a ∈ S) :
    #(Joint S a x y) ≤ #(E S ((y - x) / 2)) := by
  let f : ℝ → ℝ := fun u ↦ u + (x + y) / 2
  have hf : Function.Injective f := by
    intro u v huv
    exact add_right_cancel huv
  have hsub : f '' Joint S a x y ⊆ E S ((y - x) / 2) := by
    rintro _ ⟨u, ⟨ha, hx, hy⟩, rfl⟩
    dsimp [E, f]
    refine ⟨?_, ?_, ?_⟩
    · rw [show u + (x + y) / 2 - (y - x) / 2 = u + x by ring]
      exact hx
    · rw [show u + (x + y) / 2 + (y - x) / 2 = u + y by ring]
      exact hy
    · intro hm
      apply hs _ ha _ h
      rw [show u + a + ((x + y) / 2 - a) = u + (x + y) / 2 by ring]
      exact hm
  exact (mk_image_eq hf).symm.trans_le (mk_subtype_mono hsub)

/-- The anchored condition alone gives a good half-translate. -/
theorem good_of_large_triples {S X : Set ℝ} (hs : SumFree S) {a : ℝ} (ha : a ∈ X)
    (h : ∀ x ∈ X, ∀ y ∈ X, #(E S ((y - x) / 2)) < #(Joint S a x y)) :
    Good S (HalfShift a X) := by
  have hmid : ∀ x ∈ X, ∀ y ∈ X, (x + y) / 2 - a ∉ S := by
    intro x hx y hy hxy
    exact (h x hx y hy).not_ge (joint_le_defect hs hxy)
  refine ⟨?_, Set.add_subset_iff.mpr ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change (x - a) / 2 ∉ S
    rw [show (x - a) / 2 = (x + a) / 2 - a by ring]
    exact hmid x hx a ha
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [show (x - a) / 2 + (y - a) / 2 = (x + y) / 2 - a by ring]
    exact hmid x hx y hy

theorem obstructed_triple {S X : Set ℝ} (hs : SumFree S) (hn : ¬ Attained S)
    (hcard : #X = 𝔠) {a : ℝ} (ha : a ∈ X) :
    ∃ x ∈ X, ∃ y ∈ X, #(Joint S a x y) ≤ #(E S ((y - x) / 2)) ∧
      #(E S ((y - x) / 2)) < 𝔠 := by
  have hsmall := smallE_of_not_attained hs hn
  by_contra h
  have ht : ∀ x ∈ X, ∀ y ∈ X, #(E S ((y - x) / 2)) < #(Joint S a x y) := by
    intro x hx y hy
    exact lt_of_not_ge (fun hle ↦ h ⟨x, hx, y, hy, hle, hsmall _⟩)
  have hg := good_of_large_triples hs ha ht
  exact hn ⟨_, hg.1, (halfShift_card _ _).trans hcard, hg.2⟩

def Trace (S : Set ℝ) (F : Filter ℝ) : Set ℝ := {x | {u : ℝ | u + x ∈ S} ∈ F}

theorem trace_small {S : Set ℝ} (hs : SumFree S) (hn : ¬ Attained S)
    (F : Filter ℝ) (hu : ∀ U ∈ F, 𝔠 ≤ #U) : #(Trace S F) < 𝔠 := by
  have hle : #(Trace S F) ≤ 𝔠 := by rw [← mk_real]; exact mk_set_le _
  apply lt_of_le_of_ne hle
  intro he
  have hne : (Trace S F).Nonempty := by
    by_contra! h
    have he₀ : (0 : Cardinal.{0}) = 𝔠 := by simpa [h] using he
    exact (aleph0_pos.trans_le aleph0_le_continuum).ne he₀
  obtain ⟨a, ha⟩ := hne
  obtain ⟨x, hx, y, hy, hc, he'⟩ := obstructed_triple hs hn he ha
  have hF : Joint S a x y ∈ F :=
    Filter.inter_mem ha (Filter.inter_mem hx hy)
  exact he'.not_ge ((hu _ hF).trans hc)

theorem finite_obstruction {S X : Set ℝ} (hs : SumFree S) (hn : ¬ Attained S)
    (hcard : #X = 𝔠) {a : ℝ} (ha : a ∈ X) :
    ∃ B ⊆ X, B.Finite ∧ a ∈ B ∧ B.ncard ≤ 3 ∧
      #({u : ℝ | ∀ x ∈ B, u + x ∈ S} : Set ℝ) < 𝔠 := by
  obtain ⟨x, hx, y, hy, hc, he⟩ := obstructed_triple hs hn hcard ha
  refine ⟨{a, x, y}, by simp [Set.insert_subset_iff, ha, hx, hy], by simp, by simp, ?_, ?_⟩
  · exact (Set.ncard_insert_le _ _).trans
      (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp)))
  · have sub : {u : ℝ | ∀ z ∈ ({a,x,y} : Set ℝ), u + z ∈ S} ⊆ Joint S a x y := by
      intro u hu
      exact ⟨hu a (by simp), hu x (by simp), hu y (by simp)⟩
    exact (mk_subtype_mono sub).trans_lt (hc.trans_lt he)

theorem trace_midpoint {S : Set ℝ} (he : SmallE S)
    (F : Filter ℝ) (hf : ∀ Z : Set ℝ, #Z < 𝔠 → Zᶜ ∈ F)
    {x y : ℝ} (hx : x ∈ Trace S F) (hy : y ∈ Trace S F) :
    (x + y) / 2 ∈ Trace S F := by
  obtain ⟨Z, hz, ht⟩ := simultaneous_tests he (ι := Unit)
    (by simpa using (one_lt_aleph0.trans continuum_cof)) (fun _ ↦ x) (fun _ ↦ y)
  exact Filter.mem_of_superset (Filter.inter_mem (hf Z hz) (Filter.inter_mem hx hy))
    (fun u hu ↦ ht u hu.1 () hu.2.1 hu.2.2)

end E949

/-!
# Popular differences and common translates

Fix T and suppose a + T lies in S. Every x in the core of T has a
β-positive family of witnesses u in T with a + u and x + u in S.
Discarding a set of cardinality less than the continuum forces all
dyadic intermediate translates simultaneously, with no loss of
β-positivity. This is a necessary condition, not a solution to #949.

The final theorem is stronger than a separate bound for each anchor:
a single β-small exceptional set of neighbours works for **all**
anchors, with no bound on the cardinality of the set of anchors.
-/
open Cardinal Set
open scoped Pointwise
namespace E949.Beta

def Anchor (S T : Set ℝ) (a : ℝ) : Prop := ∀ u ∈ T, u + a ∈ S

def Rich (S : Set ℝ) (d : ℝ) : Prop :=
  #({z : ℝ | z ∈ S ∧ z + d ∈ S} : Set ℝ) = 𝔠

def Segment (S T : Set ℝ) (a x : ℝ) :=
  {u ∈ T | ∀ n k : ℕ, k ≤ 2 ^ n → u + a + (k : ℝ) / 2 ^ n * (x - a) ∈ S}

variable {S T U : Set ℝ} {x y a : ℝ}

theorem Anchor.mono (ha : Anchor S T a) (hs : U ⊆ T) : Anchor S U a :=
  fun u hu ↦ ha u (hs hu)

theorem anchor_N (S T : Set ℝ) (x : ℝ) : Anchor S (N S T x) x := by
  intro u hu
  rw [add_comm]
  exact hu.2

/-- The same witness set supplies a continuum of representations
for any difference of two anchors. -/
theorem rich_of_anchors (h : Positive S T) (ha : Anchor S T a) (hx : Anchor S T x) :
    Rich S (x - a) := by
  let f : ℝ → ℝ := fun u ↦ u + a
  have hf : Function.Injective f := fun _ _ huv ↦ add_right_cancel huv
  have hi : f '' T ⊆ {z : ℝ | z ∈ S ∧ z + (x - a) ∈ S} := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨ha u hu, ?_⟩
    rw [show f u + (x - a) = u + x by dsimp [f]; ring]
    exact hx u hu
  have hle := mk_subtype_mono hi
  rw [mk_image_eq hf, h.full] at hle
  unfold Rich
  exact hle.antisymm' (by rw [← mk_real]; exact mk_set_le _)

theorem Rich.not_dangerous {d : ℝ} (h : Rich S d) (ctx : Affine.Counter S) :
    ¬ Dangerous S d :=
  fun hd ↦ (small_overlap ctx.sf (smallE_of_not_attained ctx.sf ctx.no) hd).ne h

theorem rich_of_core (ha : Anchor S T a) (hx : x ∈ Core S T) :
    Rich S (x - a) :=
  rich_of_anchors (mem_core.mp hx).2 (ha.mono (U := N S T x) fun _ h ↦ h.1) (anchor_N S T x)

/-- No dyadic contraction can belong to S, including the endpoint. -/
theorem off_of_core (ctx : Affine.Counter S) (ha : Anchor S T a) (hx : x ∈ Core S T)
    (n k : ℕ) (hk : k ≤ 2 ^ n) : (k : ℝ) / 2 ^ n * (x - a) ∉ S := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simpa using zero_notMem ctx.sf
  exact fun hs ↦ (rich_of_core ha hx).not_dangerous ctx ⟨n, k, hpos, hk, hs⟩

theorem segment_exception (he : SmallE S) (ha : Anchor S T a) (hx : Anchor S T x) :
    #(T \ Segment S T a x : Set ℝ) < 𝔠 := by
  obtain ⟨Z, hz, hm⟩ := line_dyadic he (x - a)
  suffices T \ Segment S T a x ⊆ (fun z : ℝ ↦ z - a) '' Z from
    (mk_subtype_mono this).trans_lt (mk_image_le.trans_lt hz)
  rintro u ⟨hu, hne⟩
  refine ⟨u + a, ?_, add_sub_cancel_right _ _⟩
  by_contra h
  exact hne ⟨hu, hm _ h (ha _ hu) (by
    rw [show u + a + (x - a) = u + x by ring]; exact hx _ hu)⟩

theorem segment_positive (ctx : Affine.Counter S) (ha : Anchor S T a) (hx : x ∈ Core S T) :
    Positive S (Segment S (N S T x) a x) := by
  have h := segment_exception (smallE_of_not_attained ctx.sf ctx.no)
    (ha.mono (U := N S T x) fun _ h ↦ h.1) (anchor_N S T x)
  exact ((mem_core.mp hx).2.remove (small_of_card S h)).mono
    (fun _ hu ↦ by_contra fun hn ↦ hu.2 ⟨hu.1, hn⟩)

/-- Joint dyadic interpolation for any fewer than cf(continuum)
specified pairs of anchors. Each pair may have distinct endpoints. -/
theorem joint_segments {ι : Type} (he : SmallE S) (h : Positive S T)
    (hi : #ι < (𝔠 : Cardinal.{0}).ord.cof) (f g : ι → ℝ)
    (hf : ∀ i, Anchor S T (f i)) (hg : ∀ i, Anchor S T (g i)) :
    ∃ U ⊆ T, Positive S U ∧ ∀ i, U ⊆ Segment S T (f i) (g i) := by
  let Z := ⋃ i, T \ Segment S T (f i) (g i)
  have hz : #Z < 𝔠 := small_union hi _ (fun i ↦ segment_exception he (hf i) (hg i))
  refine ⟨T \ Z, sdiff_subset, h.remove (small_of_card S hz), ?_⟩
  intro i u hu
  by_contra hn
  exact hu.2 (mem_iUnion.mpr ⟨i, hu.1, hn⟩)

/-- For a fixed x the exception is independent of *every* anchor of T.
No positivity assumption on T, nor on the neighbourhood of x, is needed. -/
theorem obstructed_neighbors (ctx : Affine.Counter S) (T : Set ℝ) (x : ℝ) :
    Small S {y ∈ N S T x | ∃ a : ℝ, Anchor S T a ∧ (x + y) / 2 - a ∈ S} := by
  refine (bad_small ctx (N S T x)).mono ?_
  rintro y ⟨hy, a, ha, hmid⟩
  refine ⟨hy, small_of_card S ?_⟩
  have hs : N S (N S T x) y ⊆ Joint S a x y := by
    rintro u ⟨⟨hu, hu'⟩, hu''⟩
    exact ⟨ha _ hu, by rwa [add_comm], by rwa [add_comm]⟩
  exact (mk_subtype_mono hs).trans_lt ((joint_le_defect ctx.sf hmid).trans_lt
    (smallE_of_not_attained ctx.sf ctx.no _))

end E949.Beta

/-!
# Essential anchors

For a β-positive set T, essential anchors are those shifts that send T
into S modulo the bounded-good-subset ideal. They form a set of cardinal
strictly below the continuum, closed under dyadic interpolation. Passing
to the neighbourhood in T of a generic vertex strictly enlarges this set.
The extension theorem is not a limit-stage argument: an intersection of
infinitely many positive sets need not be positive.
-/
open Cardinal Set
open scoped Pointwise
namespace E949.Beta

def Centers (S T : Set ℝ) := {a : ℝ | Small S (T \ N S T a)}

variable {S T U : Set ℝ} {a x y : ℝ}

theorem Anchor.center (h : Anchor S T a) : a ∈ Centers S T := by
  have he : T \ N S T a = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    exact hz.2 ⟨hz.1, by rw [add_comm]; exact h z hz.1⟩
  exact small_of_card S (by simpa [he] using (aleph0_pos.trans aleph0_lt_continuum : (0 : Cardinal.{0}) < 𝔠))

theorem centers_anti (hu : U ⊆ T) : Centers S T ⊆ Centers S U := by
  intro a ha
  change Small S (T \ N S T a) at ha
  exact ha.mono (fun _ h ↦ ⟨hu h.1, fun h' ↦ h.2 ⟨h.1, h'.2⟩⟩)

theorem Positive.restrict_center (ht : Positive S T) (ha : a ∈ Centers S T) :
    Positive S (N S T a) :=
  (ht.remove ha).mono fun _ hz ↦ by_contra fun hn ↦ hz.2 ⟨hz.1, hn⟩

/-- Simultaneously turn fewer than cf(continuum) many essential anchors
into literal anchors on a positive subset. -/
theorem realize_centers (ht : Positive S T) {ι : Type}
    (hi : #ι < (𝔠 : Cardinal.{0}).ord.cof) (f : ι → ℝ)
    (hf : ∀ i, f i ∈ Centers S T) :
    ∃ U ⊆ T, Positive S U ∧ ∀ i, Anchor S U (f i) := by
  let Z := ⋃ i, T \ N S T (f i)
  have hz : Small S Z := small_iUnion hi _ hf
  refine ⟨T \ Z, sdiff_subset, ht.remove hz, ?_⟩
  intro i u hu
  rw [add_comm]
  by_contra hn
  exact hu.2 (mem_iUnion.mpr ⟨i, hu.1, fun he ↦ hn he.2⟩)

/-- A β-positive common-neighbourhood for each triple of centres. -/
theorem centers_joint (ht : Positive S T) (ha : a ∈ Centers S T)
    (hx : x ∈ Centers S T) (hy : y ∈ Centers S T) : Positive S (T ∩ Joint S a x y) := by
  have h1 : Small S (T \ N S T a) := ha
  have h2 : Small S (T \ N S T x) := hx
  have h3 : Small S (T \ N S T y) := hy
  refine (ht.remove (h1.union (h2.union h3))).mono ?_
  rintro u ⟨hu, hn⟩
  refine ⟨hu, ?_, ?_, ?_⟩
  · rw [add_comm]
    exact by_contra fun h ↦ hn (Or.inl ⟨hu, fun hu' ↦ h hu'.2⟩)
  · rw [add_comm]
    exact by_contra fun h ↦ hn (Or.inr (Or.inl ⟨hu, fun hu' ↦ h hu'.2⟩))
  · rw [add_comm]
    exact by_contra fun h ↦ hn (Or.inr (Or.inr ⟨hu, fun hu' ↦ h hu'.2⟩))

theorem centers_good (ctx : Affine.Counter S) (ht : Positive S T) (ha : a ∈ Centers S T) :
    Good S (HalfShift a (Centers S T)) := by
  refine good_of_large_triples ctx.sf ha ?_
  intro x hx y hy
  rw [((centers_joint ht ha hx hy).mono inter_subset_right).full]
  exact smallE_of_not_attained ctx.sf ctx.no _

theorem centers_small (ctx : Affine.Counter S) (ht : Positive S T) :
    #(Centers S T) < 𝔠 := by
  rcases (Centers S T).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · simpa [h] using (aleph0_pos.trans aleph0_lt_continuum : (0 : Cardinal.{0}) < 𝔠)
  rw [← halfShift_card a]
  exact ctx.small _ (centers_good ctx ht ha)

theorem centers_rich (ht : Positive S T) (ha : a ∈ Centers S T)
    (hx : x ∈ Centers S T) : Rich S (x - a) := by
  have h := centers_joint ht ha hx hx
  exact rich_of_anchors h (fun _ hu ↦ hu.2.1) (fun _ hu ↦ hu.2.2.1)

theorem centers_dyadic (he : SmallE S) (ha : a ∈ Centers S T)
    (hx : x ∈ Centers S T) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    a + (k : ℝ) / 2 ^ n * (x - a) ∈ Centers S T := by
  let U := N S T a ∩ N S T x
  have h₁ : Anchor S U a := (anchor_N S T a).mono inter_subset_left
  have h₂ : Anchor S U x := (anchor_N S T x).mono inter_subset_right
  have h₃ := small_of_card S (segment_exception he h₁ h₂)
  have ha' : Small S (T \ N S T a) := ha
  have hx' : Small S (T \ N S T x) := hx
  refine ((ha'.union hx').union h₃).mono ?_
  rintro u ⟨hu, hn⟩
  by_cases hua : u ∈ N S T a
  · by_cases hux : u ∈ N S T x
    · refine Or.inr ⟨⟨hua, hux⟩, fun h ↦ hn ⟨hu, ?_⟩⟩
      rw [add_comm _ u, ← add_assoc]
      exact h.2 n k hk
    · exact Or.inl (Or.inr ⟨hu, hux⟩)
  · exact Or.inl (Or.inl ⟨hu, hua⟩)

/-- For β-almost every x in T, the new neighbourhood is positive
and its set of centres contains all old ones and x, which is new. -/
theorem centers_extension (ctx : Affine.Counter S) (ht : Positive S T) :
    ∃ U ⊆ T, Small S (T \ U) ∧ Positive S U ∧
      ∀ x ∈ U, Positive S (N S T x) ∧ x ∉ Centers S T ∧
        insert x (Centers S T) ⊆ Centers S (N S T x) := by
  have h := (bad_small ctx T).union (small_of_card S (centers_small ctx ht))
  refine ⟨T \ (Bad S T ∪ Centers S T), sdiff_subset,
    h.mono (fun _ hz ↦ by_contra fun hn ↦ hz.2 ⟨hz.1, hn⟩), ht.remove h, ?_⟩
  intro x hx
  have hc : x ∈ Core S T := ⟨hx.1, fun hb ↦ hx.2 (Or.inl hb)⟩
  exact ⟨(mem_core.mp hc).2, fun h' ↦ hx.2 (Or.inr h'),
    insert_subset (anchor_N S T x).center (centers_anti fun _ hz ↦ hz.1)⟩

end E949.Beta

/-!
# Small sets of shifts at the continuum

A set of reals is called syndetic here if it meets every additive coset
of some subfield of cardinality less than the continuum. Equivalently it
covers the line by fewer than continuum many translates. The use of a
subfield in place of a rational subspace just packages closure of the shift
set under the arithmetic operations used below.
-/
open Cardinal Set
open scoped Pointwise
namespace E949

def Hits (T K : Set ℝ) (x : ℝ) : Prop := ∃ h ∈ K, x + h ∈ T

def Syndetic (T : Set ℝ) : Prop :=
  ∃ H : Subfield ℝ, #H < 𝔠 ∧ ∀ x : ℝ, Hits T H x

variable {S T U K : Set ℝ}

theorem small_union₂ (ht : #T < 𝔠) (hu : #U < 𝔠) : #(T ∪ U : Set ℝ) < 𝔠 :=
  (mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_le_continuum ht hu)

theorem small_field (hk : #K < 𝔠) :
    ∃ H : Subfield ℝ, #H < 𝔠 ∧ K ⊆ H :=
  ⟨Subfield.closure K, (Subfield.cardinalMk_closure_le_max _).trans_lt
    (max_lt hk aleph0_lt_continuum), Subfield.subset_closure⟩

theorem Hits.mono {x : ℝ} (hx : Hits T K x) (h : K ⊆ U) : Hits T U x := by
  obtain ⟨a, ha, he⟩ := hx
  exact ⟨a, h ha, he⟩

theorem syndetic_of_hits (hk : #K < 𝔠) (h : ∀ x : ℝ, Hits T K x) :
    Syndetic T := by
  obtain ⟨H, hH, hs⟩ := small_field hk
  exact ⟨H, hH, fun x ↦ (h x).mono hs⟩

theorem syndetic_of_few_misses (hk : #K < 𝔠)
    (hm : #({x : ℝ | ¬ Hits T K x} : Set ℝ) < 𝔠) : Syndetic T := by
  let U := {x : ℝ | ¬ Hits T K x}
  have hex : ∃ x : ℝ, Hits T K x := by
    by_contra! h
    have he : (univ : Set ℝ) ⊆ U := fun x _ ↦ h x
    have ha : #(univ : Set ℝ) < 𝔠 := (mk_subtype_mono he).trans_lt hm
    simp [mk_real] at ha
  obtain ⟨x, a, -, hxa⟩ := hex
  let f := fun y : ℝ ↦ x + a - y
  apply syndetic_of_hits (small_union₂ hk (show #(f '' U) < 𝔠 from mk_image_le.trans_lt hm))
  intro y
  by_cases h : Hits T K y
  · exact h.mono subset_union_left
  · refine ⟨f y, Or.inr ⟨y, h, rfl⟩, ?_⟩
    rw [show y + f y = x + a by dsimp [f]; ring]
    exact hxa

/-- A local maximality test for adding a single vertex. -/
theorem maximal_good (ctx : Affine.Counter S) :
    ∃ A : Set ℝ, Good S A ∧ ∀ B : Set ℝ, Good S B → A ⊆ B → B ⊆ A := by
  obtain ⟨A, -, hg, -, hm⟩ := maximal_budget (S := S) (κ := 𝔠) univ
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ _ _ ↦ le_rfl) (fun B _ ↦ ctx.small B)
  exact ⟨A, hg, fun B hB ↦ hm B (subset_univ _) hB (fun _ _ ↦ le_rfl)⟩

/-- The standard maximal-good-set syndeticity argument. -/
theorem syndetic_of_counter (ctx : Affine.Counter S) : Syndetic S := by
  obtain ⟨A, hg, hm⟩ := maximal_good ctx
  obtain ⟨s, hs⟩ := ctx.has_point
  have hsmall : #({s} : Set ℝ) < 𝔠 := by
    simpa using (one_lt_aleph0.trans aleph0_lt_continuum : (1 : Cardinal.{0}) < 𝔠)
  obtain ⟨H, hH, hsub⟩ := small_field (small_union₂ (ctx.small A hg) hsmall)
  have ha : A ⊆ H := subset_union_left.trans hsub
  have hsH : s ∈ H := hsub (Or.inr (mem_singleton _))
  have hy : ∀ y : ℝ, y + y ∉ S → Hits S H y := by
    intro y hyy
    by_cases hy' : y ∈ S
    · exact ⟨0, H.zero_mem, by simpa using hy'⟩
    by_cases hit : ∃ a ∈ A, a + y ∈ S
    · obtain ⟨a, hA, he⟩ := hit
      exact ⟨a, ha hA, by rwa [add_comm]⟩
    push Not at hit
    have h1 : Good S {y} := by
      refine ⟨?_, Set.add_subset_iff.mpr ?_⟩
      · rintro _ rfl
        exact hy'
      rintro _ rfl _ rfl
      exact hyy
    have h2 := good_union hg h1 (by rintro a hA _ rfl; exact hit a hA)
    have hyA : y ∈ A := hm _ h2 subset_union_left (Or.inr (mem_singleton _))
    exact ⟨s - y, H.sub_mem hsH (ha hyA), by simpa using hs⟩
  refine ⟨H, hH, ?_⟩
  intro x
  by_cases hx : x + x ∈ S
  · have hn : x + s / 2 + (x + s / 2) ∉ S := by
      rw [show x + s / 2 + (x + s / 2) = x + x + s by ring]
      exact ctx.sf _ hx _ hs
    obtain ⟨h, hh, he⟩ := hy _ hn
    exact ⟨s / 2 + h, H.add_mem (H.div_mem hsH (by norm_num)) hh, by rwa [← add_assoc]⟩
  exact hy x hx

end E949

/-!
# Passing from bounded sections to a cover of the real line

A square whose every ordered pair can be covered from one of its two
vertices by a uniformly bounded set has cardinality at most the successor
of that bound. At a singular cardinal this is still strictly smaller than
the ambient size. This argument is the two-variable device in the note
on popular differences, related to the finite grid method of Cinna Davis
and OpenAI Codex. Its general form below allows two different uses.
-/
open Cardinal Set
open scoped Pointwise
namespace E949

def Miss (T K : Set ℝ) := {x : ℝ | ¬ Hits T K x}

variable {S T U K : Set ℝ} {ρ : Cardinal.{0}}

/-- Sharp for an arbitrary family of bounded sections: on a successor
cardinal one can let the section of each ordinal be its predecessors. -/
theorem square_bound (hω : ℵ₀ ≤ ρ) (F : ℝ → Set ℝ) (hf : ∀ y, #(F y) ≤ ρ)
    (h : ∀ x ∈ U, ∀ y ∈ U, x ∈ F y ∨ y ∈ F x) : #U ≤ Order.succ ρ := by
  by_contra! hbig
  obtain ⟨A, ha, hsize⟩ := le_mk_iff_exists_subset.mp hbig.le
  have hs : U ⊆ ⋃ x ∈ A, F x := by
    intro y hy
    by_contra hn
    have hA : A ⊆ F y := by
      intro x hx
      exact (h x (ha hx) y hy).resolve_right (fun he ↦ hn (mem_biUnion hx he))
    exact (Order.lt_succ ρ).not_ge (hsize.symm.trans_le
      ((mk_subtype_mono hA).trans (hf y)))
  have hcard : #(⋃ x ∈ A, F x) ≤ #A * ρ := by
    refine (mk_biUnion_le _ _).trans (mul_le_mul' le_rfl (ciSup_le' ?_))
    exact fun x ↦ hf x.1
  have hlim := hω.trans (Order.lt_succ ρ).le
  exact hbig.not_ge ((mk_subtype_mono hs).trans
    (hcard.trans (mul_le_of_le hlim hsize.le (Order.lt_succ ρ).le)))

/-- Let R meet every coset of a small subfield. In suitable translated
coordinates u,v both u+v and u-v lie in R. If at least one of u,v then
falls in the indicated section of the other, and the missed points have
uniformly bounded intersections with these sections, T is syndetic. -/
theorem plane_transfer {R : Set ℝ} (hk : (𝔠 : Cardinal.{0}).IsSingular)
    (hr : Syndetic R) (hK : #K < 𝔠) (hρ : ρ < 𝔠) (P : ℝ → Set ℝ)
    (hp : ∀ u v : ℝ, u + v ∈ R → u - v ∈ R → u ∈ P v ∨ v ∈ P u)
    (hb : ∀ w : ℝ, #(Miss T K ∩ P w : Set ℝ) ≤ ρ) : Syndetic T := by
  obtain ⟨H₀, h₀, hit⟩ := hr
  obtain ⟨H, hH, hi⟩ := small_field (small_union₂ hK (show #(H₀ : Set ℝ) < 𝔠 from h₀))
  have hsub : (H₀ : Set ℝ) ⊆ H := subset_union_right.trans hi
  have hadd : ∀ x ∈ Miss T H, ∀ t ∈ H, x + t ∈ Miss T K := by
    rintro x hx t ht ⟨k, hk', h⟩
    exact hx ⟨t + k, H.add_mem ht (hi (Or.inl hk')), by rwa [← add_assoc]⟩
  let F (y : ℝ) := ⋃ p : H × H, (fun z : ℝ ↦ z - p.1.val) ''
    (Miss T K ∩ P (y + p.2.val))
  let σ := max ℵ₀ (#(H × H) * ρ)
  have hσ : σ < 𝔠 := by
    refine max_lt aleph0_lt_continuum (mul_lt_of_lt aleph0_le_continuum ?_ hρ)
    rw [mk_prod, lift_id]
    exact mul_lt_of_lt aleph0_le_continuum hH hH
  have hF : ∀ y, #(F y) ≤ σ := by
    intro y
    refine (mk_iUnion_le _).trans (le_trans ?_ (le_max_right _ _))
    exact mul_le_mul' le_rfl (ciSup_le' (fun _ ↦ mk_image_le.trans (hb _)))
  apply syndetic_of_few_misses (show #(H : Set ℝ) < 𝔠 from hH)
  refine lt_of_le_of_lt (square_bound (U := Miss T H) (le_max_left _ _) F hF ?_)
    (hk.isSuccLimit.succ_lt hσ)
  intro x hx y hy
  obtain ⟨h, hh, h₁⟩ := hit (x + y)
  obtain ⟨g, hg, h₂⟩ := hit (x - y)
  let t := (h + g) / 2
  let w := (h - g) / 2
  have ht : t ∈ H := H.div_mem (H.add_mem (hsub hh) (hsub hg)) (by norm_num)
  have hw : w ∈ H := H.div_mem (H.sub_mem (hsub hh) (hsub hg)) (by norm_num)
  have hs : x + t + (y + w) ∈ R := by
    rw [show x + t + (y + w) = x + y + h by dsimp [t, w]; ring]
    exact h₁
  have hd : x + t - (y + w) ∈ R := by
    rw [show x + t - (y + w) = x - y + g by dsimp [t, w]; ring]
    exact h₂
  rcases hp _ _ hs hd with hu | hv
  · exact Or.inl (mem_iUnion.mpr ⟨(⟨t, ht⟩, ⟨w, hw⟩), x + t,
      ⟨hadd x hx t ht, hu⟩, add_sub_cancel_right _ _⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨(⟨w, hw⟩, ⟨t, ht⟩), y + w,
      ⟨hadd y hy w hw, hv⟩, add_sub_cancel_right _ _⟩)

end E949

/-!
# A ranked local-to-global lemma

If on every single translated neighbourhood a relation can be satisfied
using a small family of parameters, with uniformly small exceptions on
each admissible set, the same is true globally. Admissible sets can be
any hereditary class whose pairwise sums avoid S.

The two quantities that need simultaneous control at singular continuum
are the local family size and the local bound on exceptions. We use their
maximum as the rank. Including the shift zero explicitly accounts for
admissible sets that may meet S.
-/
open Cardinal Set
open scoped Pointwise
namespace E949

def Thin (Q : Set ℝ → Prop) (T : Set ℝ) : Prop :=
  ∃ ρ < (𝔠 : Cardinal.{0}), ∀ A ⊆ T, Q A → #A ≤ ρ

def Unhit (P : ℝ → ℝ → Prop) (K : Set ℝ) (x : ℝ) : Prop := ¬ ∃ k ∈ K, P x k

def Hereditary (Q : Set ℝ → Prop) : Prop := ∀ ⦃U V⦄, Q U → V ⊆ U → Q V

variable {S T U K : Set ℝ} {Q : Set ℝ → Prop} {P : ℝ → ℝ → Prop}

theorem Thin.mono (h : Thin Q T) (hu : U ⊆ T) : Thin Q U := by
  obtain ⟨ρ, hρ, hh⟩ := h
  exact ⟨ρ, hρ, fun A ha ↦ hh A (ha.trans hu)⟩

theorem thin_of_card (Q : Set ℝ → Prop) (h : #T < 𝔠) : Thin Q T :=
  ⟨#T, h, fun _ hi _ ↦ mk_subtype_mono hi⟩

theorem Unhit.restrict {x : ℝ} (h : Unhit P K x) (hu : U ⊆ K) : Unhit P U x := by
  rintro ⟨k, hk, h'⟩
  exact h ⟨k, hu hk, h'⟩

/-- Only the family of hitting centres, not the whole universe, must fit
under the rank budget. Zero is included even if not in the domain T. -/
theorem ranked_centers (ctx : Affine.Counter S) (T : Set ℝ) (r : ℝ → Cardinal.{0})
    (hr : ∀ x, r x < 𝔠) :
    ∃ C : Set ℝ, 0 ∈ C ∧ ∃ ρ < (𝔠 : Cardinal.{0}), #C ≤ ρ ∧
      RankBound r C ρ ∧ BoundedAt S (Avoid S T C) ρ := by
  obtain ⟨B, -, -, σ, hσ, hB, hb, hbound⟩ :=
    uniform_hitting ctx.sing S T (fun A _ ↦ ctx.small A) r (fun x _ ↦ hr x)
  let C := ({0} : Set ℝ) ∪ B
  have hc : #C < 𝔠 := small_union₂
    (by simpa using (one_lt_aleph0.trans aleph0_lt_continuum : (1 : Cardinal.{0}) < 𝔠))
    (hB.trans_lt hσ)
  refine ⟨C, Or.inl (mem_singleton _), max #C (max (r 0) σ),
    max_lt hc (max_lt (hr 0) hσ), le_max_left _ _, ?_, ?_⟩
  · rintro x (hx | hx)
    · rw [mem_singleton_iff.mp hx]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (hb _ hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro A ha hg
    have hi : A ⊆ Avoid S T B := fun _ h ↦ ⟨(ha h).1, fun x hx ↦ (ha h).2 x (Or.inr hx)⟩
    exact (hbound A hi hg).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem ranked_cover (ctx : Affine.Counter S) (hQ : Hereditary Q)
    (hs : ∀ A, Q A → A + A ⊆ Sᶜ) (T : Set ℝ) (P : ℝ → ℝ → Prop)
    (h : ∀ c : ℝ, ∃ K : Set ℝ, #K < 𝔠 ∧
       Thin Q {y ∈ T | c + y ∈ S ∧ Unhit P K y}) :
    ∃ K : Set ℝ, #K < 𝔠 ∧ Thin Q {y ∈ T | Unhit P K y} := by
  classical
  unfold Thin at h
  choose K hk b hb hbound using h
  let r := fun c ↦ max #(K c) (b c)
  obtain ⟨C, h₀, ρ, hρ, hc, hr, hv⟩ :=
    ranked_centers ctx T r (fun c ↦ max_lt (hk c) (hb c))
  let W := ⋃ c ∈ C, K c
  have hw : #W ≤ #C * ρ := by
    refine (mk_biUnion_le _ _).trans (mul_le_mul' le_rfl (ciSup_le' ?_))
    exact fun c ↦ (le_max_left _ _).trans (hr _ c.2)
  have hm := mul_lt_of_lt aleph0_le_continuum (hc.trans_lt hρ) hρ
  refine ⟨W, hw.trans_lt hm, ρ + #C * ρ, add_lt_of_lt aleph0_le_continuum hρ hm, ?_⟩
  intro A ha hA
  have sub : A ⊆ (A ∩ Avoid S T C) ∪ ⋃ c ∈ C, {y ∈ A | c + y ∈ S} := by
    intro y hy
    by_cases h' : ∀ c ∈ C, c + y ∉ S
    · exact Or.inl ⟨hy, (ha hy).1, h'⟩
    push Not at h'
    obtain ⟨c, hh, he⟩ := h'
    exact Or.inr (mem_biUnion hh ⟨hy, he⟩)
  have hgood : Good S (A ∩ Avoid S T C) := by
    refine ⟨?_, hs _ (hQ hA inter_subset_left)⟩
    intro y hy
    exact fun hy' ↦ hy.2.2 0 h₀ (by simpa using hy')
  refine (mk_subtype_mono sub).trans ((mk_union_le _ _).trans
    (add_le_add (hv _ inter_subset_right hgood) ?_))
  refine (mk_biUnion_le _ _).trans (mul_le_mul' le_rfl (ciSup_le' ?_))
  intro c
  have hi : K c.val ⊆ W := fun _ hz ↦ mem_biUnion c.property hz
  refine le_trans (hbound c.val _ ?_ (hQ hA (fun _ hy ↦ hy.1))) ?_
  · intro y hy
    exact ⟨(ha hy.1).1, hy.2, (ha hy.1).2.restrict hi⟩
  exact (le_max_right _ _).trans (hr _ c.property)

end E949

/-!
# Popular differences cover the line up to small shifts

The residual set outside a small family of translates of the popular
differences has bounded good subsets. Applying the square lemma to the
mixed midpoint and reflection fibres upgrades this to a genuine cover.
No symmetry of S is needed for this part.
-/
open Cardinal Set
open scoped Pointwise
namespace E949

def Popular (S : Set ℝ) := {d : ℝ | Beta.Rich S d}

variable {S T : Set ℝ}

theorem popular_miss_small (ctx : Affine.Counter S) :
    ∃ K : Set ℝ, #K < 𝔠 ∧ Beta.Small S (Miss (Popular S) K) := by
  have h : ∀ a : ℝ, ∃ K : Set ℝ, #K < 𝔠 ∧ Thin (Good S)
      {y ∈ (univ : Set ℝ) | a + y ∈ S ∧ Unhit (fun u k ↦ u + k ∈ Popular S) K y} := by
    intro a
    refine ⟨{-a}, ?_, ?_⟩
    · simpa using (one_lt_aleph0.trans aleph0_lt_continuum : (1 : Cardinal.{0}) < 𝔠)
    have hb : Thin (Good S) (Beta.Bad S (Beta.N S univ a)) :=
      Beta.bad_small ctx _
    refine hb.mono ?_
    rintro y ⟨hu, hay, hn⟩
    have hy : y ∈ Beta.N S univ a := ⟨hu, hay⟩
    refine ⟨hy, ?_⟩
    by_contra hne
    refine hn ⟨-a, mem_singleton _, ?_⟩
    change y + -a ∈ Popular S
    rw [← sub_eq_add_neg]
    exact Beta.rich_of_core (Beta.anchor_N S univ a) (Beta.mem_core.mpr ⟨hy, hne⟩)
  obtain ⟨K, hk, hh⟩ := ranked_cover ctx (Q := Good S)
    (fun _ _ hA hi ↦ hA.mono hi) (fun _ hg ↦ hg.2) univ _ h
  exact ⟨K, hk, hh.mono fun _ hy ↦ ⟨mem_univ _, hy⟩⟩

theorem popular_syndetic (ctx : Affine.Counter S) : Syndetic (Popular S) := by
  obtain ⟨K, hk, ρ, hρ, hb⟩ := popular_miss_small ctx
  refine plane_transfer ctx.sing (syndetic_of_counter ctx) hk hρ
    (fun w ↦ E S w ∪ L S w) ?_ (fun w ↦ fiber_bound ctx.sf hb w)
  intro u v hup hum
  by_cases hu : u ∈ S
  · exact Or.inr (Or.inr ⟨hup, hum, fun hv ↦ ctx.sf _ hu _ hv hup⟩)
  exact Or.inl (Or.inl ⟨hum, hup, hu⟩)

end E949

/-!
# Two-sided ranked hitting

For families whose pairwise sums avoid S in both signs, two successive
ranked covers turn a local assertion at a *fixed* pair of shifts into
one uniform assertion. The second hitting set may depend on the first
centre. Its size and its exceptional-set bound are both paid for by the
first application of ranked hitting.
-/
open Cardinal Set
open scoped Pointwise
namespace E949

def PairSafe (S A : Set ℝ) : Prop := A + A ⊆ Sᶜ ∧ -A + -A ⊆ Sᶜ

variable {Q : Set ℝ → Prop} {S T U V : Set ℝ}

theorem PairSafe.mono (h : PairSafe S U) (hi : V ⊆ U) : PairSafe S V := by
  have hn : -V ⊆ -U := fun _ hy ↦ hi hy
  exact ⟨(Set.add_subset_add hi hi).trans h.1, (Set.add_subset_add hn hn).trans h.2⟩

theorem card_negative (T : Set ℝ) : #(-T : Set ℝ) = #T := by
  rw [← Set.image_neg_eq_neg]
  exact mk_image_eq neg_injective

theorem Thin.flip (h : Thin Q U) (hi : ∀ z ∈ V, -z ∈ U) :
    Thin (fun A ↦ Q (-A)) V := by
  obtain ⟨ρ, hρ, hb⟩ := h
  refine ⟨ρ, hρ, ?_⟩
  intro A ha hA
  rw [← card_negative]
  refine hb _ ?_ hA
  intro z hz
  simpa using hi (-z) (ha hz)

theorem Thin.unflip (h : Thin (fun A ↦ Q (-A)) U) (hi : ∀ z ∈ V, -z ∈ U) : Thin Q V := by
  obtain ⟨ρ, hρ, hb⟩ := h.flip hi
  exact ⟨ρ, hρ, fun A ha hA ↦ hb _ ha (by simpa using hA)⟩

theorem paired_cover (ctx : Affine.Counter S) (hQ : Hereditary Q)
    (hs : ∀ A, Q A → PairSafe S A) (T : Set ℝ)
    (h : ∀ a b : ℝ, ∃ K : Set ℝ, #K < 𝔠 ∧
      Thin Q {y : ℝ | a + y ∈ S ∧ b - y ∈ S ∧ ¬ Hits T K y}) :
    ∃ K : Set ℝ, #K < 𝔠 ∧ Thin Q (Miss T K) := by
  let P := fun y k : ℝ ↦ y + k ∈ T
  let R := fun A : Set ℝ ↦ Q (-A)
  have hR : Hereditary R := by
    intro A B ha hi
    exact hQ ha (fun _ hz ↦ hi hz)
  have hneg : ∀ A, R A → A + A ⊆ Sᶜ := by
    intro A hA
    simpa using (hs (-A) hA).2
  have step : ∀ a : ℝ, ∃ K : Set ℝ, #K < 𝔠 ∧
      Thin Q {y ∈ (univ : Set ℝ) | a + y ∈ S ∧ Unhit P K y} := by
    intro a
    let D := {z : ℝ | a + -z ∈ S}
    let P' := fun z k : ℝ ↦ P (-z) k
    have step' : ∀ b : ℝ, ∃ K : Set ℝ, #K < 𝔠 ∧
        Thin R {z ∈ D | b + z ∈ S ∧ Unhit P' K z} := by
      intro b
      obtain ⟨K, hk, ht⟩ := h a b
      refine ⟨K, hk, ht.flip ?_⟩
      rintro z ⟨hz, hb, hn⟩
      exact ⟨hz, by simpa using hb, hn⟩
    obtain ⟨K, hk, ht⟩ := ranked_cover ctx hR hneg D P' step'
    refine ⟨K, hk, Thin.unflip ht ?_⟩
    rintro y ⟨-, hy, hn⟩
    exact ⟨by simpa [D] using hy, by simpa [Unhit, P'] using hn⟩
  obtain ⟨K, hk, ht⟩ := ranked_cover ctx hQ (fun A ha ↦ (hs A ha).1) univ P step
  exact ⟨K, hk, ht.mono (fun _ hy ↦ ⟨mem_univ _, hy⟩)⟩

end E949

/-!
# The symmetric part meets every coset of a small subfield

A ranked-hitting proof of the symmetric-part reduction. The underlying
observation about reflection fibres is from Cinna Davis and OpenAI Codex,
`research/erdos-949-sum-free-avoidance/SYMMETRIC-PART.md` in
`1337isnot1337/solved-conjectures`. Here the argument uses two nested rank
bounds rather than an exhaustion by parametrized blocks.
-/
open Cardinal Set
open scoped Pointwise
namespace E949

def Both (S : Set ℝ) := {u : ℝ | u ∈ S ∧ -u ∈ S}

def Slice (S : Set ℝ) (h : ℝ) := {u : ℝ | h + u ∈ S ∧ h - u ∈ S}

def Cross (S : Set ℝ) (a b : ℝ) := {y : ℝ | a + y ∈ S ∧ b - y ∈ S}

variable {S T K : Set ℝ} {a b h : ℝ} {ρ : Cardinal.{0}}

theorem both_symmetric (S : Set ℝ) : Symmetric (Both S) := by
  intro u
  simp only [Both, mem_ofPred_eq, neg_neg, and_comm]

theorem slice_negative (S : Set ℝ) (h : ℝ) : -Slice S h = Slice S h := by
  ext u
  simp only [Slice, Set.mem_neg, mem_ofPred_eq, sub_neg_eq_add, ← sub_eq_add_neg, and_comm]

theorem slice_safe (hs : SumFree S) (h : ℝ) : PairSafe S (Slice S h) := by
  have ha : Slice S h + Slice S h ⊆ Sᶜ := by
    refine Set.add_subset_iff.mpr ?_
    intro x hx y hy hxy
    apply hs _ hx.2 _ hxy
    rw [show h - x + (x + y) = h + y by ring]
    exact hy.1
  exact ⟨ha, by rwa [slice_negative]⟩

theorem slice_exception (ctx : Affine.Counter S) (h : ℝ) :
    #(Slice S h \ Both S : Set ℝ) < 𝔠 := by
  have hl := ctx.small _ (good_L ctx.sf h)
  have hn : #(-L S h : Set ℝ) < 𝔠 := (card_negative _).trans_lt hl
  refine lt_of_le_of_lt (mk_subtype_mono ?_) (small_union₂ hl hn)
  rintro u ⟨hu, hne⟩
  by_cases h' : u ∈ S
  · have hv : -u ∈ Slice S h := by
      change u ∈ -Slice S h
      rwa [slice_negative]
    exact Or.inr ⟨hv.1, hv.2, fun hm ↦ hne ⟨h', hm⟩⟩
  exact Or.inl ⟨hu.1, hu.2, h'⟩

theorem cross_shift {y : ℝ} (hy : y ∈ Cross S a b) :
    y + (a - b) / 2 ∈ Slice S ((a + b) / 2) := by
  constructor
  · rw [show (a + b) / 2 + (y + (a - b) / 2) = a + y by ring]
    exact hy.1
  rw [show (a + b) / 2 - (y + (a - b) / 2) = b - y by ring]
  exact hy.2

theorem cross_exception (ctx : Affine.Counter S) (a b : ℝ) :
    #({y ∈ Cross S a b | y + (a - b) / 2 ∉ Both S} : Set ℝ) < 𝔠 := by
  let f := fun z : ℝ ↦ z + (a - b) / 2
  have hf : Function.Injective f := fun _ _ h ↦ add_right_cancel h
  rw [← mk_image_eq hf]
  refine lt_of_le_of_lt (mk_subtype_mono ?_) (slice_exception ctx ((a + b) / 2))
  rintro _ ⟨y, ⟨hy, hh⟩, rfl⟩
  exact ⟨cross_shift hy, hh⟩

theorem both_miss_thin (ctx : Affine.Counter S) :
    ∃ K : Set ℝ, #K < 𝔠 ∧ Thin (PairSafe S) (Miss (Both S) K) := by
  refine paired_cover ctx (fun _ _ hs hi ↦ hs.mono hi) (fun _ hs ↦ hs) _ ?_
  intro a b
  refine ⟨{(a - b) / 2}, ?_, (thin_of_card _ (cross_exception ctx a b)).mono ?_⟩
  · simpa using (one_lt_aleph0.trans aleph0_lt_continuum : (1 : Cardinal.{0}) < 𝔠)
  rintro y ⟨ha, hb, hn⟩
  exact ⟨⟨ha, hb⟩, fun he ↦ hn ⟨_, mem_singleton _, he⟩⟩

/-- Shifts into S in both signs give shifts into reflection fibres.
Their uniformly small misses cost at most one product of small cardinals. -/
theorem slice_transfer (hs : Syndetic S) (hk : #K < 𝔠) (hρ : ρ < 𝔠)
    (hb : ∀ w : ℝ, #(Miss T K ∩ Slice S w : Set ℝ) ≤ ρ) : Syndetic T := by
  obtain ⟨B, hB, hit⟩ := hs
  obtain ⟨H, hH, hi⟩ := small_field (small_union₂ hk (show #(B : Set ℝ) < 𝔠 from hB))
  have hsub : (B : Set ℝ) ⊆ H := subset_union_right.trans hi
  let P (p : H × H) := (fun z : ℝ ↦ z - p.1.val) '' (Miss T K ∩ Slice S p.2.val)
  have hPP : #(⋃ p, P p) < 𝔠 := by
    have he : #(H × H) < 𝔠 := by
      rw [mk_prod, lift_id]
      exact mul_lt_of_lt aleph0_le_continuum hH hH
    refine lt_of_le_of_lt ((mk_iUnion_le P).trans (mul_le_mul' le_rfl ?_))
      (mul_lt_of_lt aleph0_le_continuum he hρ)
    exact ciSup_le' fun p ↦ mk_image_le.trans (hb _)
  apply syndetic_of_few_misses (show #(H : Set ℝ) < 𝔠 from hH)
  refine (mk_subtype_mono ?_).trans_lt hPP
  intro x hx
  obtain ⟨a, ha, h₁⟩ := hit x
  obtain ⟨b, hb', h₂⟩ := hit (-x)
  let t := (a - b) / 2
  let w := (a + b) / 2
  have ht : t ∈ H := H.div_mem (H.sub_mem (hsub ha) (hsub hb')) (by norm_num)
  have hw : w ∈ H := H.div_mem (H.add_mem (hsub ha) (hsub hb')) (by norm_num)
  have hy : x ∈ Cross S a b := ⟨by rwa [add_comm], by rwa [sub_eq_add_neg, add_comm]⟩
  have hm : x + t ∈ Miss T K := by
    rintro ⟨k, hk', he⟩
    exact hx ⟨t + k, H.add_mem ht (hi (Or.inl hk')), by rwa [← add_assoc]⟩
  exact mem_iUnion.mpr ⟨(⟨t, ht⟩, ⟨w, hw⟩), x + t,
    ⟨hm, cross_shift hy⟩, add_sub_cancel_right _ _⟩

theorem both_syndetic (ctx : Affine.Counter S) : Syndetic (Both S) := by
  obtain ⟨K, hk, ρ, hρ, hb⟩ := both_miss_thin ctx
  exact slice_transfer (syndetic_of_counter ctx) hk hρ
    (fun w ↦ hb _ inter_subset_left ((slice_safe ctx.sf w).mono inter_subset_right))

end E949

/-!
# Popular differences of the symmetric part

Under a singular-continuum counterexample, the set R of all points of S
whose negatives lie in S has a family of popular differences meeting every
coset of a small rational vector space. See `symmetric_popular_cover`.

This is the first theorem in the accompanying note on popular differences.
The proof here uses the positive core rather than repeated gluing of a
parametrized family. A fixed pair of shifts a,b is handled first. Passing
to all shifts uses the two-sided ranked-cover principle and then the
two-variable section argument. No union of unboundedly many small
exceptional sets is assumed to be small.
-/
open Cardinal Set
open scoped Pointwise
namespace E949

def PairGood (S A : Set ℝ) : Prop := PairSafe S A ∧ A ⊆ Sᶜ

variable {S T U : Set ℝ} {a b y : ℝ}

theorem Beta.Positive.reduce (h : Beta.Positive S T) (hu : U ⊆ S) :
    Beta.Positive U T := by
  rintro ⟨ρ, hρ, hb⟩
  refine h ⟨ρ, hρ, ?_⟩
  intro A ha hg
  exact hb A ha ⟨hg.1.trans (compl_subset_compl.mpr hu), hg.2.trans (compl_subset_compl.mpr hu)⟩

/-- At a core point y in a fixed cross, (y-a)/2 is represented by
continuum many pairs of symmetric points. -/
theorem popular_of_cross_core (ctx : Affine.Counter S) (hy : y ∈ Beta.Core S (Cross S a b)) :
    (y - a) / 2 ∈ Popular (Both S) := by
  let X := Beta.N S (Cross S a b) y
  let Z := fun c : ℝ ↦ {u ∈ Cross S c b | u + (c - b) / 2 ∉ Both S}
  have hz : #(Z a ∪ Z y : Set ℝ) < 𝔠 :=
    small_union₂ (cross_exception ctx a b) (cross_exception ctx y b)
  have hx : Beta.Positive S X := (Beta.mem_core.mp hy).2
  have hp : Beta.Positive (Both S) (X \ (Z a ∪ Z y)) :=
    (hx.remove (Beta.small_of_card S hz)).reduce (fun _ hu ↦ hu.1)
  rw [show (y - a) / 2 = (y - b) / 2 - (a - b) / 2 by ring]
  refine Beta.rich_of_anchors hp ?_ ?_
  · rintro u ⟨hu, hn⟩
    exact by_contra fun h ↦ hn (Or.inl ⟨hu.1, h⟩)
  rintro u ⟨hu, hn⟩
  exact by_contra fun h ↦ hn (Or.inr ⟨⟨hu.2, hu.1.2⟩, h⟩)

theorem popular_both_miss (ctx : Affine.Counter S) :
    ∃ K : Set ℝ, #K < 𝔠 ∧
      Thin (PairGood S) (Miss {u : ℝ | u / 2 ∈ Popular (Both S)} K) := by
  have hmono : Hereditary (PairGood S) :=
    fun _ _ h hi ↦ ⟨h.1.mono hi, hi.trans h.2⟩
  refine paired_cover ctx hmono (fun _ h ↦ h.1) _ ?_
  intro a b
  refine ⟨{-a}, ?_, ?_⟩
  · simpa using (one_lt_aleph0.trans aleph0_lt_continuum : (1 : Cardinal.{0}) < 𝔠)
  obtain ⟨ρ, hρ, hb⟩ := Beta.bad_small ctx (Cross S a b)
  refine ⟨ρ, hρ, ?_⟩
  intro A ha hA
  refine hb A ?_ ⟨hA.2, hA.1.1⟩
  intro y hy
  obtain ⟨hu, hv, hn⟩ := ha hy
  have hcross : y ∈ Cross S a b := ⟨hu, hv⟩
  refine ⟨hcross, ?_⟩
  by_contra he
  refine hn ⟨-a, mem_singleton _, ?_⟩
  change (y + -a) / 2 ∈ Popular (Both S)
  rw [← sub_eq_add_neg]
  exact popular_of_cross_core ctx (Beta.mem_core.mpr ⟨hcross, he⟩)

/-- The square reduction is applied after the symmetric-part reduction.
This ensures the sections on both axes are pair-safe in both signs. -/
theorem popular_both_syndetic (ctx : Affine.Counter S) : Syndetic (Popular (Both S)) := by
  obtain ⟨K, hk, ρ, hρ, hb⟩ := popular_both_miss ctx
  have h : Syndetic {u : ℝ | u / 2 ∈ Popular (Both S)} := by
    refine plane_transfer ctx.sing (both_syndetic ctx) hk hρ (fun w ↦ Slice S w \ S) ?_ ?_
    · intro u v hup hum
      by_cases hu : u ∈ S
      · exact Or.inr ⟨⟨hup.1, hum.1⟩, fun hv ↦ ctx.sf _ hu _ hv hup.1⟩
      exact Or.inl ⟨⟨by rw [add_comm]; exact hup.1, by rw [← neg_sub]; exact hum.2⟩, hu⟩
    intro w
    exact hb _ inter_subset_left
      ⟨(slice_safe ctx.sf w).mono (fun _ hu ↦ hu.2.1), fun _ hu ↦ hu.2.2⟩
  obtain ⟨H, hH, hh⟩ := h
  refine ⟨H, hH, ?_⟩
  intro x
  obtain ⟨k, hk', he⟩ := hh (2 * x)
  exact ⟨k / 2, H.div_mem hk' (by norm_num), by
    rw [show x + k / 2 = (2 * x + k) / 2 by ring]; exact he⟩

/-- A rational subspace meeting the exact coset formulation of the result. -/
theorem Syndetic.subspace (h : Syndetic T) :
    ∃ H : Submodule ℚ ℝ, #H < 𝔠 ∧ ∀ x : ℝ, ∃ t ∈ H, x + t ∈ T := by
  obtain ⟨F, hf, hs⟩ := h
  let H : Submodule ℚ ℝ := {
    carrier := F
    zero_mem' := F.zero_mem
    add_mem' := F.add_mem
    smul_mem' := by
      intro q x hx
      rw [Rat.smul_def]
      exact F.mul_mem (SubfieldClass.ratCast_mem F q) hx }
  exact ⟨H, hf, hs⟩

theorem symmetric_popular_cover (hs : SumFree S) (hk : (𝔠 : Cardinal.{0}).IsSingular)
    (hn : ¬ Attained S) :
    ∃ H : Submodule ℚ ℝ, #H < 𝔠 ∧ ∀ x : ℝ, ∃ h ∈ H,
      #({z : ℝ | (z ∈ S ∧ -z ∈ S) ∧
        (z + (x + h) ∈ S ∧ -(z + (x + h)) ∈ S)} : Set ℝ) = 𝔠 :=
  (popular_both_syndetic (S := S) ⟨hs, hk, hn⟩).subspace

end E949

/-!
# Dyadic segments in the symmetric part, simultaneously on every coset

For a counterexample at a singular continuum, a single small subfield works
for every coset. For its chosen direction, continuum many starting points
work at once for every dyadic depth and both signs. This does not assert
that arbitrary rational interpolation follows from dyadic interpolation.
-/

open Cardinal Set
open scoped Pointwise

namespace E949.DyadicCover

variable {S : Set ℝ} {d : ℝ}

/-- A missing midpoint in the symmetric part is missing in at least one sign. -/
theorem smallE_both (he : SmallE S) : SmallE (Both S) := by
  intro d
  have hm : #(-E S (-d) : Set ℝ) < 𝔠 := (card_negative _).trans_lt (he _)
  refine lt_of_le_of_lt (mk_subtype_mono ?_) (small_union₂ (he d) hm)
  rintro z ⟨hl, hr, hn⟩
  by_cases hz : z ∈ S
  · right
    change -z ∈ E S (-d)
    refine ⟨?_, ?_, fun h ↦ hn ⟨hz, h⟩⟩
    · rw [show -z - -d = -(z - d) by ring]
      exact hl.2
    · rw [show -z + -d = -(z + d) by ring]
      exact hr.2
  exact Or.inl ⟨hl.1, hr.1, hz⟩

/-- A whole translated dyadic interval, including its endpoints. -/
def starts (S : Set ℝ) (d : ℝ) : Set ℝ :=
  {z | ∀ n k : ℕ, k ≤ 2 ^ n → z + (k : ℝ) / 2 ^ n * d ∈ Both S}

/-- For a fixed direction, the endpoint-only test and the test at all
dyadic parameters have the same continuum-sizedness. -/
theorem popular_iff (he : SmallE S) :
    d ∈ Popular (Both S) ↔ #(starts S d) = 𝔠 := by
  let A := {z : ℝ | z ∈ Both S ∧ z + d ∈ Both S}
  change #A = 𝔠 ↔ _
  have ha : #A ≤ 𝔠 := (mk_set_le A).trans_eq mk_real
  have hb : #(starts S d) ≤ 𝔠 := (mk_set_le _).trans_eq mk_real
  constructor
  · intro h
    obtain ⟨Z, hz, hgood⟩ := line_dyadic (smallE_both he) d
    have sub : A ⊆ starts S d ∪ Z := by
      rintro z ⟨hl, hr⟩
      by_cases h' : z ∈ Z
      · exact Or.inr h'
      exact Or.inl (hgood _ h' hl hr)
    refine hb.antisymm (le_of_not_gt fun hlt ↦ ?_)
    exact ((mk_subtype_mono sub).trans_lt (small_union₂ hlt hz)).ne h
  intro h
  have sub : starts S d ⊆ A := by
    intro z hz
    exact ⟨by simpa using hz 0 0 (by decide), by simpa using hz 0 1 (by decide)⟩
  exact ha.antisymm (h.symm.trans_le (mk_subtype_mono sub))

/-- One proper subfield of size strictly below the continuum works
uniformly, independent of the coset and of the dyadic depth. -/
theorem subfield_cover (hs : SumFree S) (hk : (𝔠 : Cardinal.{0}).IsSingular)
    (hn : ¬ Attained S) :
    ∃ H : Subfield ℝ, #H < 𝔠 ∧ ∀ x : ℝ, ∃ h ∈ H,
      #({z : ℝ | ∀ n k : ℕ, k ≤ 2 ^ n →
        z + (k : ℝ) / 2 ^ n * (x + h) ∈ S ∧
        -(z + (k : ℝ) / 2 ^ n * (x + h)) ∈ S} : Set ℝ) = 𝔠 := by
  obtain ⟨H, hH, hit⟩ := popular_both_syndetic (S := S) ⟨hs, hk, hn⟩
  refine ⟨H, hH, ?_⟩
  intro x
  obtain ⟨h, hh, hd⟩ := hit x
  exact ⟨h, hh, (popular_iff (smallE_of_not_attained hs hn)).mp hd⟩

end E949.DyadicCover

/-!
# A structural alternative for every sum-free subset of the reals

The first branch is the avoidance conclusion in Erdős 949. The second
branch is a uniform dyadic obstruction, with one small subfield for all
cosets and continuum many starting points for each chosen direction.
This is a disjunction, not a decision of the unrestricted conjecture.
-/

open Cardinal Set
open scoped Pointwise

namespace E949

/-- If the avoidance conclusion fails, each coset of a single small subfield
contains a direction supporting continuum many two-sided dyadic segments.
The starting points work simultaneously at every depth. -/
public theorem avoidance_or_dyadic_cover (S : Set ℝ)
    (hs : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) :
    (∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ) ∨
      ∃ H : Subfield ℝ, #H < 𝔠 ∧ ∀ x : ℝ, ∃ h ∈ H,
        #({z : ℝ | ∀ n k : ℕ, k ≤ 2 ^ n →
          z + (k : ℝ) / 2 ^ n * (x + h) ∈ S ∧
          -(z + (k : ℝ) / 2 ^ n * (x + h)) ∈ S} : Set ℝ) = 𝔠 := by
  by_cases ha : Attained S
  · exact Or.inl ha
  have hreg : ¬ (𝔠 : Cardinal.{0}).IsRegular := fun hr ↦ ha (Regular.attained hr hs)
  exact Or.inr (DyadicCover.subfield_cover hs
    (Cardinal.IsSingular.of_not_isRegular aleph0_le_continuum hreg) ha)

end E949
