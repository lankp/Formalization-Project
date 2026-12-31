/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorOfPoints.lean
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorFpqcSheaf.lean
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorClosedSubschemes.lean
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorRepresentableLocal.lean
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorOpenSubfunctor.lean
StacksFrontier/AlgebraicGeometry/Picard/HilbertAbelMapDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; parts of six files in one; names of
modules, texts, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange

/-!
# The Hilbert functor of points

Let $X$ be a scheme over $S$ and $d$ a natural number. The *degree-$d$ Hilbert functor of points*
$\mathrm{Hilb}^d_{X/S}$ sends a scheme $T$ over $S$ to the set of closed subschemes of $X \times_S
T$ that are finite locally free of rank $d$ over $T$.

## Main definitions

* `DCAG.Hilbert.HilbertFamily`: the elements of $\mathrm{Hilb}^d_{X/S}(T)$, called Hilbert families.
* `DCAG.Hilbert.baseChange`: the base change of a Hilbert family.
* `DCAG.Hilbert.hilbertFunctorOfRank`: the functor.
* `DCAG.Hilbert.RepresentsHilbertFunctorOfRank`: a scheme over $S$ that represents the functor.

## Main results

* `DCAG.Hilbert.isPullback_familyBaseChangeMap`: $X \times_S T'$ is the fibre product of
  $X \times_S T$ and $T'$ over $T$.
* `DCAG.Hilbert.RepresentsHilbertFunctorOfRank.isoOver`: a scheme that represents the functor is
  unique up to isomorphism.

## Implementation notes

A closed subscheme is given by its ideal sheaf, so that two Hilbert families are equal if their
ideal sheaves are (`DCAG.Hilbert.HilbertFamily.ext`).

## References

* [Stacks Project, Section 0B94](https://stacks.math.columbia.edu/tag/0B94)
* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Hilbert

/-! ### Hilbert families -/

/-- The canonical map `X ×_S T' ⟶ X ×_S T` associated to a morphism `T' ⟶ T` over `S`. -/
def familyBaseChangeMap {S : Scheme.{u}} (X : Over S) {T' T : Over S} (g : T' ⟶ T) :
    ((Over.pullback T'.hom).obj X).left ⟶ ((Over.pullback T.hom).obj X).left :=
  pullback.map X.hom T'.hom X.hom T.hom (𝟙 _) g.left (𝟙 _) (by simp) (by simp)

/-- The map `X ×_S T' ⟶ X ×_S T` is compatible with the projections to `X`. -/
@[reassoc (attr := simp)]
theorem familyBaseChangeMap_fst {S : Scheme.{u}} (X : Over S) {T' T : Over S} (g : T' ⟶ T) :
    familyBaseChangeMap X g ≫ pullback.fst X.hom T.hom = pullback.fst X.hom T'.hom :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

/-- The map `X ×_S T' ⟶ X ×_S T` lies over `T' ⟶ T`. -/
@[reassoc (attr := simp)]
theorem familyBaseChangeMap_snd {S : Scheme.{u}} (X : Over S) {T' T : Over S} (g : T' ⟶ T) :
    familyBaseChangeMap X g ≫ pullback.snd X.hom T.hom = pullback.snd X.hom T'.hom ≫ g.left :=
  pullback.lift_snd _ _ _

/-- The map `X ×_S T' ⟶ X ×_S T` lies over `T' ⟶ T`, with the structure morphisms of the objects
over `T'` and `T`. -/
theorem familyBaseChangeMap_comp_hom {S : Scheme.{u}} (X : Over S) {T' T : Over S} (g : T' ⟶ T) :
    familyBaseChangeMap X g ≫ ((Over.pullback T.hom).obj X).hom =
      ((Over.pullback T'.hom).obj X).hom ≫ g.left :=
  familyBaseChangeMap_snd X g

/-- The canonical map `X ×_S T ⟶ Y ×_S T` induced by a morphism `X ⟶ Y` over `S`. -/
def familyAmbientMap {S : Scheme.{u}} {X Y : Over S} (i : X ⟶ Y) (T : Over S) :
    ((Over.pullback T.hom).obj X).left ⟶ ((Over.pullback T.hom).obj Y).left :=
  pullback.map X.hom T.hom Y.hom T.hom i.left (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- **The set `Hilb^d_{X/S}(T)`** [Stacks, Section 0B94]: the closed subschemes of `X ×_S T` that
are finite locally free of rank `d` over `T`, each given by its ideal sheaf. -/
@[stacks 0B94 "the set `Hilb^d_{X/S}(T)`"]
structure HilbertFamily {S : Scheme.{u}} (X T : Over S) (d : ℕ) where
  /-- The ideal sheaf on `X ×_S T` cutting out the family. -/
  ideal : ((Over.pullback T.hom).obj X).left.IdealSheafData
  /-- The closed subscheme cut out by `ideal` is finite locally free of rank `d` over `T`. -/
  isFiniteLocallyFreeOfRank :
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank
      (ideal.subschemeι ≫ ((Over.pullback T.hom).obj X).hom) d

/-- A Hilbert family is determined by its ideal sheaf. -/
@[ext]
theorem HilbertFamily.ext {S : Scheme.{u}} {X T : Over S} {d : ℕ} {Z W : HilbertFamily X T d}
    (h : Z.ideal = W.ideal) : Z = W := by
  obtain ⟨I, hI⟩ := Z
  obtain ⟨J, hJ⟩ := W
  subst h
  rfl

/-! ### Base change, and the functor -/

/-- For `T' ⟶ T` over `S` the scheme `A ×_S T'` is the fibre product of `A ×_S T` and `T'` over
`T`. -/
private theorem isPullback_pullback_map_snd {S A T T' : Scheme.{u}} (a : A ⟶ S) (b : T ⟶ S)
    (c : T' ⟶ S) (h : T' ⟶ T) (hc : c = h ≫ b)
    (w₁ : a ≫ 𝟙 S = 𝟙 A ≫ a) (w₂ : c ≫ 𝟙 S = h ≫ b) :
    IsPullback (pullback.map a c a b (𝟙 A) h (𝟙 S) w₁ w₂)
      (pullback.snd a c) (pullback.snd a b) h := by
  subst hc
  refine IsPullback.of_right (h₁₂ := pullback.fst a b) ?_ ?_ (IsPullback.of_hasPullback a b)
  · have e : pullback.map a (h ≫ b) a b (𝟙 A) h (𝟙 S) w₁ w₂ ≫ pullback.fst a b =
        pullback.fst a (h ≫ b) := by
      simp only [pullback.map, pullback.lift_fst, Category.comp_id]
    simpa [e] using IsPullback.of_hasPullback a (h ≫ b)
  · simp only [pullback.map, pullback.lift_snd]

/-- **`X ×_S T'` is the fibre product of `X ×_S T` and `T'` over `T`.** -/
theorem isPullback_familyBaseChangeMap {S : Scheme.{u}} (X : Over S) {T' T : Over S}
    (g : T' ⟶ T) :
    IsPullback (familyBaseChangeMap X g) ((Over.pullback T'.hom).obj X).hom
      ((Over.pullback T.hom).obj X).hom g.left :=
  isPullback_pullback_map_snd X.hom T.hom T'.hom g.left (Over.w g).symm (by simp) (by simp)

/-- The base change to `T'` of a closed subscheme of `X ×_S T`, as a cartesian square. -/
theorem isPullback_familyBaseChangeMap_subschemeι {S : Scheme.{u}} (X : Over S)
    {T' T : Over S} (g : T' ⟶ T)
    (I : ((Over.pullback T.hom).obj X).left.IdealSheafData) :
    IsPullback
      ((I.comapIso (familyBaseChangeMap X g)).hom ≫
        pullback.snd (familyBaseChangeMap X g) I.subschemeι)
      ((I.comap (familyBaseChangeMap X g)).subschemeι ≫ ((Over.pullback T'.hom).obj X).hom)
      (I.subschemeι ≫ ((Over.pullback T.hom).obj X).hom) g.left :=
  (AlgebraicGeometry.isPullback_of_isClosedImmersion
      (I.comap (familyBaseChangeMap X g)).subschemeι I.subschemeι _ (familyBaseChangeMap X g)
      (by
        rw [← Scheme.IdealSheafData.comapIso_hom_fst, Category.assoc, Category.assoc,
          pullback.condition])
      (by simp [Scheme.IdealSheafData.ker_subschemeι])).flip.paste_vert
    (isPullback_familyBaseChangeMap X g)

/-- **The base change of a Hilbert family** along a morphism `T' ⟶ T` over `S`
[Stacks, Section 0B94]. -/
@[stacks 0B94 "base change of families"]
def baseChange {S : Scheme.{u}} (X : Over S) {T' T : Over S} {d : ℕ} (g : T' ⟶ T)
    (Z : HilbertFamily X T d) : HilbertFamily X T' d where
  ideal := Z.ideal.comap (familyBaseChangeMap X g)
  isFiniteLocallyFreeOfRank :=
    have := Z.isFiniteLocallyFreeOfRank
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback
      (isPullback_familyBaseChangeMap_subschemeι X g Z.ideal)

/-- The ideal sheaf of the base change is the inverse image of the ideal sheaf. -/
theorem baseChange_ideal {S : Scheme.{u}} (X : Over S) {T' T : Over S} {d : ℕ} (g : T' ⟶ T)
    (Z : HilbertFamily X T d) :
    (baseChange X g Z).ideal = Z.ideal.comap (familyBaseChangeMap X g) :=
  rfl

/-- The map `X ×_S T ⟶ X ×_S T` of the identity of `T` is the identity. -/
theorem familyBaseChangeMap_id {S : Scheme.{u}} (X : Over S) (T : Over S) :
    familyBaseChangeMap X (𝟙 T) = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_ <;>
    simp [familyBaseChangeMap, pullback.map]

/-- The map `X ×_S T'' ⟶ X ×_S T` of a composite is the composite of the maps. -/
theorem familyBaseChangeMap_comp {S : Scheme.{u}} (X : Over S) {T'' T' T : Over S}
    (g : T'' ⟶ T') (h : T' ⟶ T) :
    familyBaseChangeMap X (g ≫ h) = familyBaseChangeMap X g ≫ familyBaseChangeMap X h := by
  refine pullback.hom_ext ?_ ?_ <;>
    simp only [familyBaseChangeMap, pullback.map, Category.assoc, Category.comp_id,
      pullback.lift_fst, pullback.lift_snd, pullback.lift_snd_assoc, Over.comp_left]

/-- Base change along the identity is the identity. -/
theorem baseChange_id {S : Scheme.{u}} (X : Over S) {T : Over S} {d : ℕ}
    (Z : HilbertFamily X T d) : baseChange X (𝟙 T) Z = Z := by
  refine HilbertFamily.ext ?_
  rw [baseChange_ideal, familyBaseChangeMap_id, Scheme.IdealSheafData.comap_id]

/-- Base change along a composite is the composite of the base changes. -/
theorem baseChange_comp {S : Scheme.{u}} (X : Over S) {T'' T' T : Over S} {d : ℕ}
    (g : T'' ⟶ T') (h : T' ⟶ T) (Z : HilbertFamily X T d) :
    baseChange X (g ≫ h) Z = baseChange X g (baseChange X h Z) := by
  refine HilbertFamily.ext ?_
  rw [baseChange_ideal, baseChange_ideal, baseChange_ideal, familyBaseChangeMap_comp,
    Scheme.IdealSheafData.comap_comp]

/-- **The degree-`d` Hilbert functor of points `Hilb^d_{X/S}`** [Stacks, Section 0B94]: the presheaf
on the schemes over `S` whose value at `T` is the set of degree-`d` Hilbert families in `X` over
`T`, with base change. -/
@[stacks 0B94 "the functor `Hilb^d_{X/S}`"]
def hilbertFunctorOfRank {S : Scheme.{u}} (X : Over S) (d : ℕ) : (Over S)ᵒᵖ ⥤ Type u where
  obj T := HilbertFamily X T.unop d
  map g := ↾fun Z ↦ baseChange X g.unop Z
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro Z
    exact baseChange_id X Z
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro Z
    exact baseChange_comp X h.unop g.unop Z

/-! ### Representing schemes -/

/-- **A scheme `H` over `S` representing the degree-`d` Hilbert functor of `X`**: a bijection
between the morphisms `T ⟶ H` over `S` and the degree-`d` Hilbert families over `T`, natural in `T`.
-/
structure RepresentsHilbertFunctorOfRank {S : Scheme.{u}} (X H : Over S) (d : ℕ) where
  /-- The bijection between morphisms to `H` and families. -/
  family : ∀ {T : Over S}, (T ⟶ H) ≃ HilbertFamily X T d
  /-- The family of `g ≫ f` is the base change along `g` of the family of `f`. -/
  naturality : ∀ {T' T : Over S} (g : T' ⟶ T) (f : T ⟶ H),
    (family (g ≫ f)).ideal = (family f).ideal.comap (familyBaseChangeMap X g)

namespace RepresentsHilbertFunctorOfRank

variable {S : Scheme.{u}} {X H H' : Over S} {d : ℕ}

/-- The morphism from a scheme that represents the Hilbert functor to another: that of the universal
family. -/
def compare (h : RepresentsHilbertFunctorOfRank X H d)
    (h' : RepresentsHilbertFunctorOfRank X H' d) : H ⟶ H' :=
  h'.family.symm (h.family (𝟙 H))

/-- The family of `f ≫ compare h h'` is that of `f`. -/
theorem family_comp_compare (h : RepresentsHilbertFunctorOfRank X H d)
    (h' : RepresentsHilbertFunctorOfRank X H' d) {T : Over S} (f : T ⟶ H) :
    h'.family (f ≫ compare h h') = h.family f := by
  refine HilbertFamily.ext ?_
  rw [compare, h'.naturality f (h'.family.symm (h.family (𝟙 H))), Equiv.apply_symm_apply,
    ← h.naturality f (𝟙 H), Category.comp_id]

/-- The morphisms `compare` between two representing schemes are inverse to each other. -/
theorem compare_comp_compare (h : RepresentsHilbertFunctorOfRank X H d)
    (h' : RepresentsHilbertFunctorOfRank X H' d) :
    compare h h' ≫ compare h' h = 𝟙 H := by
  refine h.family.injective ?_
  have h₁ := family_comp_compare h h' (𝟙 H)
  rw [Category.id_comp] at h₁
  rw [family_comp_compare h' h (compare h h'), h₁]

/-- **Uniqueness of the Hilbert scheme**: two schemes over `S` that represent the degree-`d` Hilbert
functor of `X` are isomorphic over `S`. -/
def isoOver (h : RepresentsHilbertFunctorOfRank X H d)
    (h' : RepresentsHilbertFunctorOfRank X H' d) : H ≅ H' where
  hom := compare h h'
  inv := compare h' h
  hom_inv_id := compare_comp_compare h h'
  inv_hom_id := compare_comp_compare h' h

/-- A scheme that represents the Hilbert functor represents the presheaf `hilbertFunctorOfRank`. -/
def representableBy (h : RepresentsHilbertFunctorOfRank X H d) :
    (hilbertFunctorOfRank X d).RepresentableBy H where
  homEquiv := h.family
  homEquiv_comp g f := HilbertFamily.ext (h.naturality g f)

end RepresentsHilbertFunctorOfRank

/-! ### Points of the base -/

/-- The spectrum of the residue field of a point `t` of `T`, as a scheme over `S`; reducible, since
it is `Over.mk`. -/
abbrev residueFieldOver {S : Scheme.{u}} (T : Over S) (t : T.left) : Over S :=
  Over.mk (T.left.fromSpecResidueField t ≫ T.hom)

/-- The morphism `Spec κ(t) ⟶ T` over `S`; reducible, since it is `Over.homMk`. -/
abbrev residueFieldOverHom {S : Scheme.{u}} (T : Over S) (t : T.left) : residueFieldOver T t ⟶ T :=
  Over.homMk (T.left.fromSpecResidueField t)

/-! ### Open subschemes of the base -/

/-- An open subscheme of a scheme over `S`, as a scheme over `S`; reducible, since it is
`Over.mk`. -/
abbrev Over.restrict {S : Scheme.{u}} (T : Over S) (V : T.left.Opens) : Over S :=
  Over.mk (V.ι ≫ T.hom)

/-- The inclusion of an open subscheme, as a morphism over `S`; reducible, since it is
`Over.homMk`. -/
abbrev Over.restrictι {S : Scheme.{u}} (T : Over S) (V : T.left.Opens) : Over.restrict T V ⟶ T :=
  Over.homMk V.ι rfl

end DCAG.Hilbert

end
