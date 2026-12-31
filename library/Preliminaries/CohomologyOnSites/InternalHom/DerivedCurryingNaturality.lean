/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCurryingNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Preliminaries.Categories.Functor.NatIsoFromModels
public import Preliminaries.Categories.IsoNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.CurryingNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurrying
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsNaturality
import Preliminaries.Tags.StacksAttribute

/-!
# The isomorphism `RSheafHom(K, RSheafHom(L, M)) ≅ RSheafHom(K ⊗ᴸ L, M)` is natural

Let `(C, O)` be a ringed site. The isomorphism
`RSheafHom(K, RSheafHom(L, M)) ≅ RSheafHom(K ⊗ᴸ L, M)` is natural in `K`, `L`, `M ∈ D(O)`. If `L` is
the class of a K-flat complex and `M` the class of a K-injective one, then it is the class of the
isomorphism of complexes `SheafHom(K, SheafHom(L, M)) ≅ SheafHom(Tot(K ⊗ L), M)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.iteratedHomFunctor`,
  `AlgebraicGeometry.RingedSite.tensorHomFunctor`: the two sides as functors of `(K, L, M)`.
* `AlgebraicGeometry.RingedSite.iteratedHomRepresentativeIso`,
  `AlgebraicGeometry.RingedSite.tensorHomRepresentativeIso`: the two sides for complexes.
* `AlgebraicGeometry.RingedSite.derivedCurryNatIso`: the natural isomorphism.

## Main results

* `AlgebraicGeometry.RingedSite.derivedCurryIso_natural`: the isomorphism is natural.
* `AlgebraicGeometry.RingedSite.derivedCurryIso_comparison`: the comparison with the isomorphism of
  complexes.

## References

* [Stacks Project, Tag 08J9](https://stacks.math.columbia.edu/tag/08J9)
* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.ModuleSections
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor tensorComplex)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The morphism of total complexes induced by `k` and `l` is the one induced by `k` followed by the
one induced by `l`. -/
private lemma map₂HomologicalComplexReg_map_map
    {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
    [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
    (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms]
    [∀ A, (F.obj A).PreservesZeroMorphisms]
    {I₁ I₂ J : Type*} (c₁ : ComplexShape I₁) (c₂ : ComplexShape I₂)
    (c : ComplexShape J) [DecidableEq J] [TotalComplexShape c₁ c₂ c]
    [∀ (K : HomologicalComplex C₁ c₁) (L : HomologicalComplex C₂ c₂),
      HomologicalComplex.HasMapBifunctorReg K L F c]
    {K K' : HomologicalComplex C₁ c₁} {L L' : HomologicalComplex C₂ c₂}
    (k : K ⟶ K') (l : L ⟶ L') :
    ((F.map₂HomologicalComplexReg c₁ c₂ c).map k).app L ≫
        ((F.map₂HomologicalComplexReg c₁ c₂ c).obj K').map l =
      HomologicalComplex.mapBifunctorMapReg k l F c := by
  change HomologicalComplex.mapBifunctorMap k (𝟙 L) F c ≫
    HomologicalComplex.mapBifunctorMap (𝟙 K') l F c = HomologicalComplex.mapBifunctorMap k l F c
  dsimp only [HomologicalComplex.mapBifunctorMap]
  rw [((F.mapBifunctorHomologicalComplex c₁ c₂).obj K').map_id,
    (F.mapBifunctorHomologicalComplex c₁ c₂).map_id]
  simp only [NatTrans.id_app, Category.id_comp, Category.comp_id,
    HomologicalComplex₂.total.map_comp]

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The category `D(O)ᵒᵖ × D(O)ᵒᵖ × D(O)`. -/
abbrev derivedTriples :=
  (DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))ᵒᵖ ×
    (DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))ᵒᵖ ×
    DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))

/-- The functor `(K, L, M) ↦ RSheafHom(K, RSheafHom(L, M))`. -/
def iteratedHomFunctor :
    derivedTriples X ⥤
      DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) where
  obj d := ((derivedSheafHomBifunctor X).obj d.1).obj
    (((derivedSheafHomBifunctor X).obj d.2.1).obj d.2.2)
  map {d e} f :=
    ((derivedSheafHomBifunctor X).map f.1).app
        (((derivedSheafHomBifunctor X).obj d.2.1).obj d.2.2) ≫
      ((derivedSheafHomBifunctor X).obj e.1).map
        (((derivedSheafHomBifunctor X).map f.2.1).app d.2.2 ≫
          ((derivedSheafHomBifunctor X).obj e.2.1).map f.2.2)
  map_id := by
    rintro ⟨d₁, d₂, d₃⟩
    simp only [CategoryTheory.prod_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.comp_id]
  map_comp {d e z} f g :=
    (congrArg (fun t ↦ ((derivedSheafHomBifunctor X).map (f.1 ≫ g.1)).app _ ≫
        ((derivedSheafHomBifunctor X).obj z.1).map t)
      ((Functor.uncurry.obj (derivedSheafHomBifunctor X)).map_comp f.2 g.2)).trans
      ((Functor.uncurry.obj (derivedSheafHomBifunctor X)).map_comp
        ((f.1, (Functor.uncurry.obj (derivedSheafHomBifunctor X)).map f.2) :
          (d.1, (Functor.uncurry.obj (derivedSheafHomBifunctor X)).obj d.2) ⟶
            (e.1, (Functor.uncurry.obj (derivedSheafHomBifunctor X)).obj e.2))
        ((g.1, (Functor.uncurry.obj (derivedSheafHomBifunctor X)).map g.2) :
          (e.1, (Functor.uncurry.obj (derivedSheafHomBifunctor X)).obj e.2) ⟶
            (z.1, (Functor.uncurry.obj (derivedSheafHomBifunctor X)).obj z.2)))

/-- The functor `(K, L, M) ↦ RSheafHom(K ⊗ᴸ L, M)`. -/
def tensorHomFunctor :
    derivedTriples X ⥤
      DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) where
  obj d := ((derivedSheafHomBifunctor X).obj
    (op (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj d.1.unop).obj
      d.2.1.unop))).obj d.2.2
  map {d e} f :=
    ((derivedSheafHomBifunctor X).map
        ((((DCAG.SheafOfModules.derivedTensorProductFunctor X).map f.1.unop).app e.2.1.unop ≫
          ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj d.1.unop).map
            f.2.1.unop).op)).app d.2.2 ≫
      ((derivedSheafHomBifunctor X).obj
        (op (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj e.1.unop).obj
          e.2.1.unop))).map f.2.2
  map_id := by
    rintro ⟨d₁, d₂, d₃⟩
    simp only [CategoryTheory.prod_id, unop_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.comp_id, op_id]
  map_comp {d e z} f g :=
    let T := Functor.uncurry.obj (DCAG.SheafOfModules.derivedTensorProductFunctor X)
    (congrArg (fun t ↦ ((derivedSheafHomBifunctor X).map (Quiver.Hom.op t)).app _ ≫
        ((derivedSheafHomBifunctor X).obj _).map (f.2.2 ≫ g.2.2))
      (T.map_comp
        ((g.1.unop, g.2.1.unop) : (z.1.unop, z.2.1.unop) ⟶ (e.1.unop, e.2.1.unop))
        ((f.1.unop, f.2.1.unop) : (e.1.unop, e.2.1.unop) ⟶ (d.1.unop, d.2.1.unop)))).trans
      ((Functor.uncurry.obj (derivedSheafHomBifunctor X)).map_comp
        (((T.map ((f.1.unop, f.2.1.unop) :
            (e.1.unop, e.2.1.unop) ⟶ (d.1.unop, d.2.1.unop))).op, f.2.2) :
          (op (T.obj (d.1.unop, d.2.1.unop)), d.2.2) ⟶
            (op (T.obj (e.1.unop, e.2.1.unop)), e.2.2))
        (((T.map ((g.1.unop, g.2.1.unop) :
            (z.1.unop, z.2.1.unop) ⟶ (e.1.unop, e.2.1.unop))).op, g.2.2) :
          (op (T.obj (e.1.unop, e.2.1.unop)), e.2.2) ⟶
            (op (T.obj (z.1.unop, z.2.1.unop)), z.2.2)))

/-- The triple of the classes of three complexes. -/
abbrev modelTriple
    (K L I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    derivedTriples X :=
  (op (DerivedCategory.Q.obj K), op (DerivedCategory.Q.obj L), DerivedCategory.Q.obj I)

/-- The isomorphism `RSheafHom(K, RSheafHom(L, I)) ≅ SheafHom(K, SheafHom(L, I))` for `L` K-flat and
`I` K-injective. -/
def iteratedHomRepresentativeIso
    (K L I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hL : DCAG.SheafOfModules.IsKFlat X.O L) [I.IsKInjective] :
    (iteratedHomFunctor X).obj (modelTriple X K L I) ≅
      DerivedCategory.Q.obj (sheafHomComplex X K (sheafHomComplex X L I).obj).obj :=
  haveI := isKInjective_sheafHomComplex_of_isKFlat X L I hL
  ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj K))).mapIso
      (derivedSheafHomComparison X L I) ≪≫
    derivedSheafHomComparison X K (sheafHomComplex X L I).obj

/-- The isomorphism `RSheafHom(K ⊗ᴸ L, I) ≅ SheafHom(Tot(K ⊗ L), I)` for `L` K-flat and `I`
K-injective. -/
def tensorHomRepresentativeIso
    (K L I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hL : DCAG.SheafOfModules.IsKFlat X.O L) [I.IsKInjective] :
    (tensorHomFunctor X).obj (modelTriple X K L I) ≅
      DerivedCategory.Q.obj
        (sheafHomComplex X (((tensorComplex X.O).obj K).obj L)
          I).obj :=
  ((derivedSheafHomBifunctor X).mapIso
        ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight K L
          hL).symm.op).app (DerivedCategory.Q.obj I) ≪≫
    derivedSheafHomComparison X (((tensorComplex X.O).obj K).obj L) I

/-- The isomorphism `RSheafHom(K, RSheafHom(L, I)) ≅ RSheafHom(K ⊗ᴸ L, I)` given by
`SheafHom(K, SheafHom(L, I)) ≅ SheafHom(Tot(K ⊗ L), I)`, for `L` K-flat and `I` K-injective. -/
def representativeCurryingIso
    (K L I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hL : DCAG.SheafOfModules.IsKFlat X.O L) [I.IsKInjective] :
    (iteratedHomFunctor X).obj (modelTriple X K L I) ≅
      (tensorHomFunctor X).obj (modelTriple X K L I) :=
  iteratedHomRepresentativeIso X K L I hL ≪≫
    DerivedCategory.Q.mapIso (sheafHomTensorCurryIso X K L I) ≪≫
      (tensorHomRepresentativeIso X K L I hL).symm

/-- `representativeCurryingIso` is the class of
`SheafHom(K, SheafHom(L, I)) ≅ SheafHom(Tot(K ⊗ L), I)`. -/
theorem representativeCurryingIso_comparison
    (K L I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hL : DCAG.SheafOfModules.IsKFlat X.O L) [I.IsKInjective] :
    (representativeCurryingIso X K L I hL).hom ≫
        (tensorHomRepresentativeIso X K L I hL).hom =
      (iteratedHomRepresentativeIso X K L I hL).hom ≫
        DerivedCategory.Q.map (sheafHomTensorCurryIso X K L I).hom := by
  dsimp only [representativeCurryingIso, Iso.trans_hom, Iso.symm_hom,
    CategoryTheory.Functor.mapIso_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {K K' L L' I I' :
    CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- The morphism of triples given by three morphisms of complexes. -/
private abbrev modelMap (k : K' ⟶ K) (l : L' ⟶ L) (m : I ⟶ I') :
    modelTriple X K L I ⟶ modelTriple X K' L' I' :=
  ((DerivedCategory.Q.map k).op, (DerivedCategory.Q.map l).op, DerivedCategory.Q.map m)

/-- The morphism `Tot(K' ⊗ L') ⟶ Tot(K ⊗ L)` induced by `k` and `l`. -/
private abbrev tensorMap (k : K' ⟶ K) (l : L' ⟶ L) :
    ((tensorComplex X.O).obj K').obj L' ⟶
      ((tensorComplex X.O).obj K).obj L :=
  HomologicalComplex.mapBifunctorMap k l (sheafTensor X.O)
    (ComplexShape.up ℤ)

/-- `iteratedHomRepresentativeIso` is natural for morphisms of complexes. -/
private lemma iteratedHomRepresentativeIso_natural
    (hL : DCAG.SheafOfModules.IsKFlat X.O L) (hL' : DCAG.SheafOfModules.IsKFlat X.O L')
    [I.IsKInjective] [I'.IsKInjective] (k : K' ⟶ K) (l : L' ⟶ L) (m : I ⟶ I') :
    (iteratedHomFunctor X).map (modelMap X k l m) ≫
        (iteratedHomRepresentativeIso X K' L' I' hL').hom =
      (iteratedHomRepresentativeIso X K L I hL).hom ≫
        DerivedCategory.Q.map (homMap X k (homMap X l m)) := by
  have := isKInjective_sheafHomComplex_of_isKFlat X L I hL
  have := isKInjective_sheafHomComplex_of_isKFlat X L' I' hL'
  have hi := derivedSheafHomComparison_naturality X l m
  have ho := derivedSheafHomComparison_naturality X k (homMap X l m)
  dsimp only [iteratedHomFunctor, iteratedHomRepresentativeIso, Iso.trans_hom,
    CategoryTheory.Functor.mapIso_hom]
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc]
  rw [hi]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← NatTrans.naturality_assoc, ho]

/-- `tensorHomRepresentativeIso` is natural for morphisms of complexes. -/
private lemma tensorHomRepresentativeIso_natural
    (hL : DCAG.SheafOfModules.IsKFlat X.O L) (hL' : DCAG.SheafOfModules.IsKFlat X.O L')
    [I.IsKInjective] [I'.IsKInjective] (k : K' ⟶ K) (l : L' ⟶ L) (m : I ⟶ I') :
    (tensorHomFunctor X).map (modelMap X k l m) ≫
        (tensorHomRepresentativeIso X K' L' I' hL').hom =
      (tensorHomRepresentativeIso X K L I hL).hom ≫
        DerivedCategory.Q.map (homMap X (tensorMap X k l) m) := by
  have ht0 : (((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).tensor.map
            (DerivedCategory.Q.map k)).app (DerivedCategory.Q.obj L') ≫
          ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).tensor.obj
            (DerivedCategory.Q.obj K)).map (DerivedCategory.Q.map l)) ≫
        ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight K L hL).hom =
      ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight K' L' hL').hom ≫
        DerivedCategory.Q.map (tensorMap X k l) := by
    rw [Category.assoc]
    exact (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight_naturality
      k l hL' hL
  have ht := iso_inv_naturality
    ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight K' L' hL')
    ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight K L hL) _ _ ht0
  have hh := derivedSheafHomComparison_naturality X (tensorMap X k l) m
  dsimp only [tensorHomFunctor, tensorHomRepresentativeIso,
    DCAG.SheafOfModules.derivedTensorProductFunctor, Quiver.Hom.unop_op, Iso.trans_hom,
    Iso.symm_hom, Iso.op, Iso.app_hom, CategoryTheory.Functor.mapIso_hom]
  simp only [Category.assoc]
  rw [NatTrans.naturality_assoc, ← hh]
  simp only [← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp, ← op_comp]
  rw [← ht]

/-- `representativeCurryingIso` is natural for morphisms of complexes. -/
private lemma representativeCurryingIso_natural
    (hL : DCAG.SheafOfModules.IsKFlat X.O L) (hL' : DCAG.SheafOfModules.IsKFlat X.O L')
    [I.IsKInjective] [I'.IsKInjective] (k : K' ⟶ K) (l : L' ⟶ L) (m : I ⟶ I') :
    (iteratedHomFunctor X).map (modelMap X k l m) ≫
        (representativeCurryingIso X K' L' I' hL').hom =
      (representativeCurryingIso X K L I hL).hom ≫
        (tensorHomFunctor X).map (modelMap X k l m) := by
  have e₁ : (iteratedHomFunctor X).map (modelMap X k l m) ≫
        (representativeCurryingIso X K' L' I' hL').hom ≫
        (tensorHomRepresentativeIso X K' L' I' hL').hom =
      (iteratedHomRepresentativeIso X K L I hL).hom ≫
        DerivedCategory.Q.map (homMap X k (homMap X l m)) ≫
        DerivedCategory.Q.map (sheafHomTensorCurryIso X K' L' I').hom := by
    rw [representativeCurryingIso_comparison X K' L' I' hL',
      ← Category.assoc ((iteratedHomFunctor X).map (modelMap X k l m)),
      iteratedHomRepresentativeIso_natural X hL hL' k l m, Category.assoc]
  have e₂ : (representativeCurryingIso X K L I hL).hom ≫
        (tensorHomFunctor X).map (modelMap X k l m) ≫
        (tensorHomRepresentativeIso X K' L' I' hL').hom =
      (iteratedHomRepresentativeIso X K L I hL).hom ≫
        DerivedCategory.Q.map (sheafHomTensorCurryIso X K L I).hom ≫
        DerivedCategory.Q.map (homMap X (tensorMap X k l) m) := by
    rw [tensorHomRepresentativeIso_natural X hL hL' k l m,
      ← Category.assoc (representativeCurryingIso X K L I hL).hom,
      representativeCurryingIso_comparison X K L I hL, Category.assoc]
  apply (cancel_mono (tensorHomRepresentativeIso X K' L' I' hL').hom).1
  rw [Category.assoc, Category.assoc, e₁, e₂, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp]
  congr 2
  simpa only [tensorComplex, map₂HomologicalComplexReg_map_map] using
    sheafHomTensorCurryIso_natural X k l m

/-- The triples of complexes whose second member is K-flat and whose third member is K-injective. -/
abbrev homTensorModels :=
  CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ ×
    {L : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ //
      DCAG.SheafOfModules.IsKFlat X.O L} ×
    {I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ //
      I.IsKInjective}

/-- The triple of the classes of a triple of complexes. -/
abbrev modelObject (a : homTensorModels X) : derivedTriples X :=
  modelTriple X a.1 a.2.1.1 a.2.2.1

/-- `representativeCurryingIso` for a triple of `homTensorModels`. -/
def modelCurrying (a : homTensorModels X) :
    (iteratedHomFunctor X).obj (modelObject X a) ≅
      (tensorHomFunctor X).obj (modelObject X a) :=
  haveI := a.2.2.2
  representativeCurryingIso X a.1 a.2.1.1 a.2.2.1 a.2.1.2

/-- `modelCurrying` is natural for morphisms of `D(O)`. -/
lemma model_currying_natural (a b : homTensorModels X)
    (f : modelObject X a ⟶ modelObject X b) :
    (iteratedHomFunctor X).map f ≫ (modelCurrying X b).hom =
      (modelCurrying X a).hom ≫ (tensorHomFunctor X).map f := by
  have := a.2.2.2
  have := b.2.2.2
  obtain ⟨m, hm⟩ := exists_Q_map_eq_of_isKInjective X f.2.2
  obtain ⟨K₀, -, uk, vk, huk, hk⟩ := exists_kFlat_common_refinement X f.1.unop
  obtain ⟨L₀, hL, ul, vl, hul, hl⟩ := exists_kFlat_common_refinement X f.2.1.unop
  have hf : f ≫ modelMap X uk ul (𝟙 b.2.2.1) = modelMap X vk vl m :=
    Prod.ext (Quiver.Hom.unop_inj hk) (Prod.ext (Quiver.Hom.unop_inj hl)
      ((congrArg (f.2.2 ≫ ·) (DerivedCategory.Q.map_id b.2.2.1)).trans
        ((Category.comp_id _).trans hm.symm)))
  have : IsIso (modelMap X uk ul (𝟙 b.2.2.1)) :=
    (isIso_prod_iff _ _).2 ⟨inferInstance, (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩⟩
  have hs := representativeCurryingIso_natural X b.2.1.2 hL uk ul (𝟙 b.2.2.1)
  have ht := representativeCurryingIso_natural X a.2.1.2 hL vk vl m
  apply (cancel_mono ((tensorHomFunctor X).map (modelMap X uk ul (𝟙 b.2.2.1)))).1
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, hf]
  refine Eq.trans ?_ ht
  rw [← hf, Functor.map_comp, Category.assoc]
  exact congrArg _ hs.symm

/-- The chosen complexes that represent a triple of objects of `D(O)`. -/
def chosenModel (d : derivedTriples X) : homTensorModels X :=
  (kInjectiveModel X d.1.unop,
    ⟨kFlatModel X d.2.1.unop, isKFlat_kFlatModel X d.2.1.unop⟩,
    ⟨kInjectiveModel X d.2.2, inferInstance⟩)

/-- The chosen complexes represent the given objects. -/
def chosenModelIso (d : derivedTriples X) : modelObject X (chosenModel X d) ≅ d :=
  ((kInjectiveModelIso X d.1.unop).symm.op).prod
    (((kFlatModelIso X d.2.1.unop).symm.op).prod (kInjectiveModelIso X d.2.2))

/-- The isomorphism `RSheafHom(K, RSheafHom(L, M)) ≅ RSheafHom(K ⊗ᴸ L, M)` as an isomorphism of
functors of `(K, L, M)`. -/
@[stacks 08J9 "functoriality in all three objects", sga "6 I 7.4" "first isomorphism"]
def derivedCurryNatIso : iteratedHomFunctor X ≅ tensorHomFunctor X :=
  NatIso.ofModels (iteratedHomFunctor X) (tensorHomFunctor X) (modelObject X)
    (modelCurrying X) (model_currying_natural X) (chosenModel X) (chosenModelIso X)

/-- On a triple of complexes `derivedCurryNatIso` is `representativeCurryingIso`. -/
theorem derivedCurryNatIso_hom_app_model
    (K L I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hL : DCAG.SheafOfModules.IsKFlat X.O L) [I.IsKInjective] :
    (derivedCurryNatIso X).hom.app (modelTriple X K L I) =
      (representativeCurryingIso X K L I hL).hom := by
  dsimp only [derivedCurryNatIso]
  exact NatIso.ofModels_hom_app_models _ _ _ _ _ _ _
    ((K, ⟨L, hL⟩, ⟨I, inferInstance⟩) : homTensorModels X)

/-- The components of `derivedCurryNatIso` are `derivedCurryIso`. -/
theorem derivedCurryNatIso_hom_app
    (K L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    (derivedCurryNatIso X).hom.app (op K, op L, M) = (derivedCurryIso X K L M).hom := by
  have : (sheafHomComplex X (kFlatModel X L) (kInjectiveModel X M)).obj.IsKInjective :=
    isKInjective_sheafHomComplex_of_isKFlat X (kFlatModel X L) (kInjectiveModel X M)
      (isKFlat_kFlatModel X L)
  have happ : (derivedCurryNatIso X).hom.app (op K, op L, M) =
      (iteratedHomFunctor X).map (chosenModelIso X (op K, op L, M)).inv ≫
        (representativeCurryingIso X (kInjectiveModel X K) (kFlatModel X L)
            (kInjectiveModel X M) (isKFlat_kFlatModel X L)).hom ≫
          (tensorHomFunctor X).map (chosenModelIso X (op K, op L, M)).hom := rfl
  rw [happ]
  dsimp only [representativeCurryingIso, iteratedHomRepresentativeIso,
    tensorHomRepresentativeIso, derivedCurryIso, derivedSheafHomObjectsModelIso,
    derivedSheafHomObjectsKFlatModelIso, derivedTensorObjectsKFlatModelIso, chosenModelIso,
    chosenModel, iteratedHomFunctor, tensorHomFunctor, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.symm, Iso.op, Iso.prod, Iso.app_hom, Iso.app_inv,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv, Quiver.Hom.unop_op]
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp_assoc, ← NatTrans.comp_app_assoc, ← op_comp,
    NatTrans.naturality]

/-- The isomorphism `RSheafHom(K, RSheafHom(L, M)) ≅ RSheafHom(K ⊗ᴸ L, M)` is natural in `K`, `L`
and `M`. -/
@[stacks 08J9 "functoriality in all three objects", sga "6 I 7.4" "functoriality, 1st iso"]
theorem derivedCurryIso_natural
    {K K' L L' M M' :
      DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (k : K' ⟶ K) (l : L' ⟶ L) (m : M ⟶ M') :
    ((derivedSheafHomBifunctor X).map k.op).app
          (((derivedSheafHomBifunctor X).obj (op L)).obj M) ≫
        ((derivedSheafHomBifunctor X).obj (op K')).map
          (((derivedSheafHomBifunctor X).map l.op).app M ≫
            ((derivedSheafHomBifunctor X).obj (op L')).map m) ≫
        (derivedCurryIso X K' L' M').hom =
      (derivedCurryIso X K L M).hom ≫
        ((derivedSheafHomBifunctor X).map
            ((((DCAG.SheafOfModules.derivedTensorProductFunctor X).map k).app L' ≫
              ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).map l).op)).app M ≫
          ((derivedSheafHomBifunctor X).obj
            (op (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K').obj L'))).map
              m := by
  have h := (derivedCurryNatIso X).hom.naturality
    (show ((op K, op L, M) : derivedTriples X) ⟶ (op K', op L', M') from (k.op, l.op, m))
  rw [derivedCurryNatIso_hom_app, derivedCurryNatIso_hom_app] at h
  dsimp only [iteratedHomFunctor, tensorHomFunctor, Quiver.Hom.unop_op] at h
  simpa only [Category.assoc] using h

/-- For `B` K-flat and `I` K-injective, `derivedCurryIso` on the classes of `A`, `B`, `I` is
`representativeCurryingIso`. -/
theorem derivedCurryIso_eq_representativeCurryingIso
    (A B I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hB : DCAG.SheafOfModules.IsKFlat X.O B) [I.IsKInjective] :
    (derivedCurryIso X (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B)
        (DerivedCategory.Q.obj I)).hom = (representativeCurryingIso X A B I hB).hom := by
  rw [← derivedCurryNatIso_hom_app]
  exact derivedCurryNatIso_hom_app_model X A B I hB

/-- For `B` K-flat and `I` K-injective, `derivedCurryIso` on the classes of `A`, `B`, `I` is the
class of the isomorphism of complexes `SheafHom(A, SheafHom(B, I)) ≅ SheafHom(Tot(A ⊗ B), I)`. -/
@[stacks 08J9 "comparison with currying of complexes"]
theorem derivedCurryIso_comparison
    (A B I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hB : DCAG.SheafOfModules.IsKFlat X.O B) [I.IsKInjective] :
    (derivedCurryIso X (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B)
            (DerivedCategory.Q.obj I)).hom ≫
        (tensorHomRepresentativeIso X A B I hB).hom =
      (iteratedHomRepresentativeIso X A B I hB).hom ≫
        DerivedCategory.Q.map (sheafHomTensorCurryIso X A B I).hom := by
  rw [derivedCurryIso_eq_representativeCurryingIso X A B I hB]
  exact representativeCurryingIso_comparison X A B I hB

end AlgebraicGeometry.RingedSite

end
