/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/EtaleDiagonalDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.EtaleUniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.EtaleDiagonalComplement

/-!
# The complement of the diagonal of a separated étale morphism

Let `f : X ⟶ Y` be separated and étale. The fibre product `X ×_Y X` is the disjoint union of the
diagonal and an open and closed subscheme. The degrees of the fibres of the latter over `X` are
smaller by one than those of `f`.

## Main definitions

* `AlgebraicGeometry.offDiagonal`: the complement of the diagonal.

## Main results

* `AlgebraicGeometry.isClosed_offDiagonal`, `AlgebraicGeometry.isAffine_offDiagonal`: it is closed,
  and affine if `X` and `Y` are.
* `AlgebraicGeometry.boundsFiberDegrees_offDiagonal_fst`: if the degrees of the fibres of `f` are at
  most `n + 1`, those of the fibres of its first projection are at most `n`.

## References

* [Stacks Project, Tag 03XW](https://stacks.math.columbia.edu/tag/03XW)
* [Stacks Project, Tag 02GE](https://stacks.math.columbia.edu/tag/02GE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-! ### The clopen decomposition of `X ×_Y X` -/

/-- The complement of the diagonal of a separated morphism `X ⟶ Y`, as an open subscheme of `X ×_Y
X`. -/
def offDiagonal [IsSeparated f] : (pullback f f).Opens :=
  ⟨(Set.range (pullback.diagonal f).base)ᶜ,
    (pullback.diagonal f).isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- The points of `offDiagonal f` are those outside the image of the diagonal. -/
theorem coe_offDiagonal [IsSeparated f] :
    (offDiagonal f : Set (pullback f f : Scheme.{u})) =
      (Set.range (pullback.diagonal f).base)ᶜ :=
  rfl

/-- The open `offDiagonal f` is disjoint from the image of the diagonal. -/
theorem disjoint_offDiagonal_range_diagonal [IsSeparated f] :
    Disjoint (offDiagonal f : Set (pullback f f : Scheme.{u}))
      (Set.range (pullback.diagonal f).base) := by
  rw [coe_offDiagonal]
  exact disjoint_compl_left

/-- For a separated étale morphism `f`, the open `offDiagonal f` is closed. -/
theorem isClosed_offDiagonal [Etale f] [IsSeparated f] :
    IsClosed (offDiagonal f : Set (pullback f f : Scheme.{u})) := by
  rw [coe_offDiagonal, isClosed_compl_iff]
  exact (isClopen_range_diagonal f).isOpen

/-- For an étale morphism `f` of affine schemes, `offDiagonal f` is affine. -/
theorem isAffine_offDiagonal [Etale f] [IsAffine X] [IsAffine Y] :
    IsAffine (offDiagonal f).toScheme := by
  have hci : IsClosedImmersion (offDiagonal f).ι :=
    IsClosedImmersion.of_isPreimmersion (offDiagonal f).ι
      (by simpa using isClosed_offDiagonal f)
  exact isAffine_of_isAffineHom (offDiagonal f).ι

/-! ### The drop in fibre degree -/

/-- A type that embeds into a type with at most `n + 1` elements, missing one of them, has at most
`n` elements. -/
private lemma cardinalMk_le_of_injective_of_notMem_range {α β : Type u} {j : α → β}
    (hj : Function.Injective j) {s : β} (hs : s ∉ Set.range j) {n : ℕ}
    (h : Cardinal.mk β ≤ ((n + 1 : ℕ) : Cardinal.{u})) : Cardinal.mk α ≤ (n : Cardinal.{u}) := by
  have hinj : Function.Injective (fun o : Option α ↦ o.elim s j) := by
    rintro (_ | a) (_ | b) h
    exacts [rfl, (hs ⟨b, h.symm⟩).elim, (hs ⟨a, h⟩).elim, congrArg some (hj h)]
  have hle := (Cardinal.mk_le_of_injective hinj).trans h
  rw [Cardinal.mk_option] at hle
  push_cast at hle
  exact Cardinal.add_one_le_add_one_iff.mp hle

/-- Let `f : X ⟶ Y` be étale, `V` an open of `X ×_Y X` disjoint from the diagonal, and `g` a point
of `X` with values in a field. If the fibre of `X ×_Y X` over `g` has at most `n + 1` points, that
of `V` has at most `n`. -/
private theorem cardinalMk_pullback_succ_le_of_disjoint_range_diagonal [Etale f]
    (V : (pullback f f).Opens)
    (hV : Disjoint (V : Set (pullback f f : Scheme.{u}))
      (Set.range (pullback.diagonal f).base))
    (n : ℕ) (k : Type u) [Field k] (g : Spec (.of k) ⟶ X)
    (hn : Cardinal.mk (pullback g (pullback.fst f f) : Scheme.{u}) ≤
      ((n + 1 : ℕ) : Cardinal.{u})) :
    Cardinal.mk (pullback g (V.ι ≫ pullback.fst f f) : Scheme.{u}) ≤ (n : Cardinal.{u}) := by
  classical
  set π := pullback.fst f f with hπ
  set b := pullback.snd g π with hb
  set j := pullback.fst b V.ι with hj
  have sq1 : IsPullback (pullback.fst g π) b g π := IsPullback.of_hasPullback _ _
  have sq2 : IsPullback j (pullback.snd b V.ι) b V.ι := IsPullback.of_hasPullback _ _
  have e : (pullback b V.ι : Scheme.{u}) ≅ pullback g (V.ι ≫ π) :=
    (sq2.paste_horiz sq1).isoIsPullback _ _ (IsPullback.of_hasPullback g (V.ι ≫ π))
  have hcard : Cardinal.mk (pullback g (V.ι ≫ π) : Scheme.{u}) =
      Cardinal.mk (pullback b V.ι : Scheme.{u}) :=
    (Cardinal.mk_congr e.hom.homeomorph.toEquiv).symm
  rw [hcard]
  have hpt : ∀ {A B C : Scheme.{u}} {p : A ⟶ B} {q : B ⟶ C} {r : A ⟶ C}, p ≫ q = r →
      ∀ x, q.base (p.base x) = r.base x := fun h x => by rw [← h]; rfl
  have hjmem : ∀ y : (pullback b V.ι : Scheme.{u}),
      b.base (j.base y) ∈ (V : Set (pullback f f : Scheme.{u})) := fun y => by
    rw [← Scheme.Opens.range_ι V, hpt pullback.condition y]
    exact ⟨_, rfl⟩
  have hcomm : (𝟙 (Spec (.of k))) ≫ g = (g ≫ pullback.diagonal f) ≫ π := by
    rw [Category.id_comp, Category.assoc, hπ, pullback.diagonal_fst, Category.comp_id]
  set s := pullback.lift (𝟙 (Spec (.of k))) (g ≫ pullback.diagonal f) hcomm with hs
  obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of k)) := inferInstance
  have hsmem : b.base (s.base x) ∈ Set.range (pullback.diagonal f).base :=
    ⟨g.base x, (hpt (pullback.lift_snd _ _ hcomm) x).symm⟩
  have : IsOpenImmersion j := by rw [hj]; infer_instance
  refine cardinalMk_le_of_injective_of_notMem_range (s := s.base x)
    j.isOpenEmbedding.injective (fun ⟨y, hy⟩ ↦ ?_) hn
  exact Set.disjoint_right.mp hV hsmem (hy ▸ hjmem y)

/-- Let `f : X ⟶ Y` be separated and étale. If the degrees of the fibres of `f` are at most `n + 1`,
those of the fibres of the first projection `offDiagonal f ⟶ X` are at most `n`. -/
theorem boundsFiberDegrees_offDiagonal_fst [Etale f] [IsSeparated f] (n : ℕ)
    (h : BoundsFiberDegrees f ((n + 1 : ℕ) : ℤ)) :
    BoundsFiberDegrees ((offDiagonal f).ι ≫ pullback.fst f f) ((n : ℕ) : ℤ) := by
  have hetale : Etale ((offDiagonal f).ι ≫ pullback.fst f f) := inferInstance
  have hπ : BoundsFiberDegrees (pullback.fst f f) ((n + 1 : ℕ) : ℤ) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := fun {_ _ : Scheme.{u}} (p : _ ⟶ _) ↦ BoundsFiberDegrees p ((n + 1 : ℕ) : ℤ))
      (IsPullback.of_hasPullback f f).flip h
  have hcard := ((etale_boundsFiberDegrees_tfae (pullback.fst f f) (n + 1)).out 1 2).mp hπ
  refine ((etale_boundsFiberDegrees_tfae ((offDiagonal f).ι ≫ pullback.fst f f) n).out 2 1).mp ?_
  intro k hk g
  exact cardinalMk_pullback_succ_le_of_disjoint_range_diagonal f (offDiagonal f)
    (disjoint_offDiagonal_range_diagonal f) n k g (hcard k g)

end AlgebraicGeometry

end
