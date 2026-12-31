/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/BifunctorTransportEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.InvertibleTransport
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorTransport

/-!
# Transporting a derived bifunctor, and invertibility, along an equivalence

Let `e : A ≌ A'` be an equivalence of abelian categories and `F`, `F'` additive bifunctors on `A`
and `A'` with K-flat resolutions in both variables and `e(F(a, b)) ≅ F'(e a, e b)`.  Then `e`
preserves K-flat complexes, `e(F^𝐋(K, L)) ≅ F'^𝐋(e K, e L)`, and `K` is invertible if and only if
`e K` is.

## Main definitions

* `CochainComplex.KFlatBifunctor.equivalenceCounitComplexIso`: the counit of `e`, read on
  cochain complexes.
* `CochainComplex.KFlatBifunctor.derivedTransportIsoOfEquivalence` and
  `derivedTransportObjIsoOfEquivalence`: `e(F^𝐋(K, L)) ≅ F'^𝐋(e K, e L)`, as an isomorphism of
  bifunctors on the derived categories and at a pair of objects.

## Main results

* `CochainComplex.KFlatBifunctor.hasTotal_mapBicomplex_of_equivalence`: the transported double
  complex has a total complex.
* `CochainComplex.KFlatBifunctor.kFlat_map_of_equivalence` and
  `kFlatLeft_map_of_equivalence`: an equivalence carrying `F` to `F'` carries K-flat complexes
  to K-flat complexes, in either variable.
* `CochainComplex.KFlatBifunctor.isInvertible_of_isInvertible_mapDerivedCategory`: the
  transport of invertibility, in the reflecting direction.
* `CochainComplex.KFlatBifunctor.isInvertible_mapDerivedCategory_of_isInvertible`: the same
  transport in the preserving direction, with the braiding asked of the target rather than of
  the source. Along an equivalence both directions are available from the same inputs, and a
  consumer carrying an object *into* the target needs this one.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
* [Stacks Project, Tag 0BFQ](https://stacks.math.columbia.edu/tag/0BFQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CochainComplex.KFlatBifunctor

variable {A A' : Type*} [Category A] [Category A'] [Abelian A] [Abelian A']
  (F : A ⥤ A ⥤ A) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ K₂ : CochainComplex A ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ F (ComplexShape.up ℤ)]
  (F' : A' ⥤ A' ⥤ A') [F'.Additive] [∀ X, (F'.obj X).Additive]
  [∀ (K₁ K₂ : CochainComplex A' ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ F' (ComplexShape.up ℤ)]
  (e : A ≌ A') [e.functor.Additive] [e.inverse.Additive]

/-- The counit of `e`, read on cochain complexes: applying `e` to the image of a complex
under `e⁻¹` gives the complex back. The commutation with the differentials is the naturality of
the counit, so nothing is checked degreewise beyond that. -/
def equivalenceCounitComplexIso (G : CochainComplex A' ℤ) :
    (e.functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((e.inverse.mapHomologicalComplex (ComplexShape.up ℤ)).obj G) ≅ G :=
  HomologicalComplex.Hom.isoOfComponents (fun i ↦ e.counitIso.app (G.X i))
    (fun i j _ ↦ by simp)

/-- A complex isomorphic to the image of an acyclic complex under `Φ` is acyclic. -/
private theorem acyclic_of_iso_map (Φ : A ⥤ A') [Φ.Additive] [PreservesFiniteLimits Φ]
    [PreservesFiniteColimits Φ]
    {X : CochainComplex A ℤ} {Y : CochainComplex A' ℤ} (hX : X.Acyclic)
    (i : (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj X ≅ Y) : Y.Acyclic :=
  fun n ↦ HomologicalComplex.ExactAt.of_iso (hX.map Φ n) i

variable (ε : ∀ a b : A, e.functor.obj ((F.obj a).obj b) ≅
    (F'.obj (e.functor.obj a)).obj (e.functor.obj b))
  (hε₁ : ∀ {a a' : A} (f : a ⟶ a') (b : A),
    e.functor.map ((F.map f).app b) ≫ (ε a' b).hom =
      (ε a b).hom ≫ (F'.map (e.functor.map f)).app (e.functor.obj b))
  (hε₂ : ∀ (a : A) {b b' : A} (g : b ⟶ b'),
    e.functor.map ((F.obj a).map g) ≫ (ε a b').hom =
      (ε a b).hom ≫ (F'.obj (e.functor.obj a)).map (e.functor.map g))

include ε hε₁ hε₂

omit [∀ (K₁ K₂ : CochainComplex A ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ F (ComplexShape.up ℤ)] [e.inverse.Additive] in
/-- The image under `e` of the double complex `F(K, L)` has a total complex. -/
theorem hasTotal_mapBicomplex_of_equivalence (K L : CochainComplex A ℤ) :
    HomologicalComplex₂.HasTotal (HomologicalComplex₂.mapBicomplex e.functor
      (((F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L))
      (ComplexShape.up ℤ) :=
  HomologicalComplex₂.hasTotal_of_iso
    (Functor.mapBifunctorBicomplexIso F F' e.functor e.functor e.functor ε
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) (fun f b ↦ hε₁ f b)
      (fun a {_ _} g ↦ hε₂ a g) K L).symm (ComplexShape.up ℤ)

/-- An equivalence carrying `F` to `F'` carries K-flat complexes to K-flat complexes. -/
theorem kFlat_map_of_equivalence (L : CochainComplex A ℤ) (hL : KFlat F L) :
    KFlat F' ((e.functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) := by
  let := fun K L ↦ hasTotal_mapBicomplex_of_equivalence F F' e ε hε₁ hε₂ K L
  intro G hG
  exact acyclic_of_iso_map e.functor (hL _ (hG.map e.inverse))
    (transportComplexIso F F' e.functor e.functor e.functor ε hε₁ hε₂ _ L ≪≫
      ((F'.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).mapIso (equivalenceCounitComplexIso e G)).app _)

/-- An equivalence that carries `F` to `F'` preserves left K-flat complexes. -/
theorem kFlatLeft_map_of_equivalence (K : CochainComplex A ℤ) (hK : KFlatLeft F K) :
    KFlatLeft F' ((e.functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  let := fun K L ↦ hasTotal_mapBicomplex_of_equivalence F F' e ε hε₁ hε₂ K L
  intro G hG
  exact acyclic_of_iso_map e.functor (hK _ (hG.map e.inverse))
    (transportComplexIso F F' e.functor e.functor e.functor ε hε₁ hε₂ K _ ≪≫
      ((F'.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj _).mapIso (equivalenceCounitComplexIso e G))

section Derived

variable [HasDerivedCategory A] [HasDerivedCategory A']
  [(kFlatQLeft F).IsLocalization (kFlatQuasiIsoLeft F)]
  [(kFlatQ F).IsLocalization (kFlatQuasiIso F)]
  [(kFlatQLeft F').IsLocalization (kFlatQuasiIsoLeft F')]
  [(kFlatQ F').IsLocalization (kFlatQuasiIso F')]

/-- The derived bifunctor transported along an equivalence: `e(F^𝐋(K, L)) ≅ F'^𝐋(e K, e L)`,
as an isomorphism of bifunctors on the derived categories. -/
def derivedTransportIsoOfEquivalence :
    derivedTransportSource F e.functor ≅ derivedTransportTarget F' e.functor e.functor :=
  letI := fun K L ↦ hasTotal_mapBicomplex_of_equivalence F F' e ε hε₁ hε₂ K L
  derivedTransportIso F F' e.functor e.functor e.functor ε hε₁ hε₂
    (fun K hK ↦ kFlatLeft_map_of_equivalence F F' e ε hε₁ hε₂ K hK)
    (fun L hL ↦ kFlat_map_of_equivalence F F' e ε hε₁ hε₂ L hL)

/-- `e(F^𝐋(K, L)) ≅ F'^𝐋(e K, e L)` at a pair of objects of the derived categories, read off
`CochainComplex.KFlatBifunctor.derivedTransportIsoOfEquivalence`. -/
def derivedTransportObjIsoOfEquivalence (K L : DerivedCategory A) :
    e.functor.mapDerivedCategory.obj (((derivedBifunctor F).obj K).obj L) ≅
      ((derivedBifunctor F').obj (e.functor.mapDerivedCategory.obj K)).obj
        (e.functor.mapDerivedCategory.obj L) :=
  ((derivedTransportIsoOfEquivalence F F' e ε hε₁ hε₂).app K).app L

/-- An equivalence carrying `F` to `F'` reflects invertibility on the derived categories. -/
theorem isInvertible_of_isInvertible_mapDerivedCategory
    (mA : MonoidalCategory (DerivedCategory A))
    (mA' : MonoidalCategory (DerivedCategory A'))
    (bA : letI := mA; BraidedCategory (DerivedCategory A))
    (cmpA : letI := mA; ∀ X Y : DerivedCategory A,
      X ⊗ Y ≅ ((derivedBifunctor F).obj X).obj Y)
    (cmpA' : letI := mA'; ∀ X Y : DerivedCategory A',
      X ⊗ Y ≅ ((derivedBifunctor F').obj X).obj Y)
    (unitε : letI := mA; letI := mA';
      e.functor.mapDerivedCategory.obj (𝟙_ (DerivedCategory A)) ≅ 𝟙_ (DerivedCategory A'))
    (K : DerivedCategory A)
    (hK : letI := mA'; MonoidalCategory.IsInvertible
      (e.functor.mapDerivedCategory.obj K)) :
    letI := mA; MonoidalCategory.IsInvertible K :=
  let := mA
  let := mA'
  let := bA
  have := DCAG.Injectives.mapDerivedCategory_isEquivalence e.functor
  MonoidalCategory.isInvertible_of_isInvertible_obj_of_tensorComparison
    e.functor.mapDerivedCategory
    (fun X Y ↦ e.functor.mapDerivedCategory.mapIso (cmpA X Y) ≪≫
      derivedTransportObjIsoOfEquivalence F F' e ε hε₁ hε₂ X Y ≪≫ (cmpA' _ _).symm)
    unitε hK

/-- An equivalence carrying `F` to `F'` preserves invertibility on the derived categories. -/
theorem isInvertible_mapDerivedCategory_of_isInvertible
    (mA : MonoidalCategory (DerivedCategory A))
    (mA' : MonoidalCategory (DerivedCategory A'))
    (bA' : letI := mA'; BraidedCategory (DerivedCategory A'))
    (cmpA : letI := mA; ∀ X Y : DerivedCategory A,
      X ⊗ Y ≅ ((derivedBifunctor F).obj X).obj Y)
    (cmpA' : letI := mA'; ∀ X Y : DerivedCategory A',
      X ⊗ Y ≅ ((derivedBifunctor F').obj X).obj Y)
    (unitε : letI := mA; letI := mA';
      e.functor.mapDerivedCategory.obj (𝟙_ (DerivedCategory A)) ≅ 𝟙_ (DerivedCategory A'))
    (K : DerivedCategory A)
    (hK : letI := mA; MonoidalCategory.IsInvertible K) :
    letI := mA'; MonoidalCategory.IsInvertible (e.functor.mapDerivedCategory.obj K) :=
  let := mA
  let := mA'
  let := bA'
  MonoidalCategory.isInvertible_of_tensorComparison_of_braided
    e.functor.mapDerivedCategory
    (fun X Y ↦ e.functor.mapDerivedCategory.mapIso (cmpA X Y) ≪≫
      derivedTransportObjIsoOfEquivalence F F' e ε hε₁ hε₂ X Y ≪≫ (cmpA' _ _).symm)
    unitε hK

end Derived

end CochainComplex.KFlatBifunctor
