/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.BifunctorTransport
public import FourierMukai.ForStacks.Homology.Tor.DerivedTensorTotalComplex
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.AffineDerivedTensor
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ToTensorCommShiftTwo
public import StacksFrontier.Homology.TotalComplexTransportShift
public import StacksFrontier.Topology.Sheaves.Cohomology.SupportedComplexes.ExactFunctorDerivedHomology

/-!
# The derived tensor product on an affine scheme

Let `A` be a commutative ring.  The functor `M ↦ M~` from `D(A)` to the derived category of
modules on `Spec A` carries the derived tensor product over `A` to the derived tensor product of
sheaves of modules: `(X ⊗ᴸ_A Y)~ ≅ X~ ⊗ᴸ Y~`, naturally in `X` and `Y`, and compatibly with the
shifts of `X`.  AxiomMath has this isomorphism for each pair of objects
(`AlgebraicGeometry.affineDerivedTensorIso`, Stacks 08DX); naturality and the shifts are added here.

## Main definitions

* `AlgebraicGeometry.specDerivedTilde`: the functor `X ↦ X~` on derived categories.
* `AlgebraicGeometry.specDerivedTensor`: the derived tensor product of modules on `Spec A`.
* `AlgebraicGeometry.tildeDerivedTensorIso`: the isomorphism `(X ⊗ᴸ_A Y)~ ≅ X~ ⊗ᴸ Y~`, natural
  in `X`.

## Main results

* `AlgebraicGeometry.tildeDerivedTensorIso_naturality`: it is natural in `Y`.

## References

* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.DerivedTensor CochainComplex.KFlatBifunctor Stacks.SheafOfModules.Tensor

universe u

noncomputable section

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Two spellings of the total complex -/

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  (F : C ⥤ C ⥤ C) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ K₁ K₂ : CochainComplex C ℤ, HomologicalComplex.HasMapBifunctor K₁ K₂ F (.up ℤ)]
  {T : DerivedCategory C ⥤ DerivedCategory C ⥤ DerivedCategory C}

/-- A morphism of bifunctors to AxiomMath's copy `map₂HomologicalComplexReg` of the total complex
of a bifunctor, as a morphism to Mathlib's `map₂CochainComplex`. -/
def ofMap₂HomologicalComplexReg
    (c : DerivedCategory.Q ⋙ T ⋙ (whiskeringLeft _ _ _).obj DerivedCategory.Q ⟶
      F.map₂HomologicalComplexReg (.up ℤ) (.up ℤ) (.up ℤ) ⋙
        (whiskeringRight _ _ _).obj DerivedCategory.Q) :
    DerivedCategory.Q ⋙ T ⋙ (whiskeringLeft _ _ _).obj DerivedCategory.Q ⟶
      F.map₂CochainComplex ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q :=
  c

/-- If `c` commutes with the shifts in both variables, so does `ofMap₂HomologicalComplexReg F c`. -/
instance instCommShift₂IntOfMap₂HomologicalComplexReg [T.CommShift₂Int]
    (c : DerivedCategory.Q ⋙ T ⋙ (whiskeringLeft _ _ _).obj DerivedCategory.Q ⟶
      F.map₂HomologicalComplexReg (.up ℤ) (.up ℤ) (.up ℤ) ⋙
        (whiskeringRight _ _ _).obj DerivedCategory.Q) [h : NatTrans.CommShift₂Int c] :
    NatTrans.CommShift₂Int (ofMap₂HomologicalComplexReg F c) :=
  h

private lemma isIso_flipAt_ofMap₂HomologicalComplexReg
    (c : DerivedCategory.Q ⋙ T ⋙ (whiskeringLeft _ _ _).obj DerivedCategory.Q ⟶
      F.map₂HomologicalComplexReg (.up ℤ) (.up ℤ) (.up ℤ) ⋙
        (whiskeringRight _ _ _).obj DerivedCategory.Q) (L : CochainComplex C ℤ)
    (h : ∀ K, IsIso ((c.app K).app L)) :
    IsIso (NatTrans.flipAt (ofMap₂HomologicalComplexReg F c) L) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact h

end CategoryTheory.Functor

/-! ### The tensor product of modules on an affine scheme -/

namespace AlgebraicGeometry

attribute [local instance] Stacks.AffineTilde.preservesFiniteColimits_tildeFunctor

variable (A : CommRingCat.{u})

/-- The functor `M ↦ M~` from `A`-modules to modules on `Spec A`, with values in AxiomMath's
category `SpecModules A`, in which the tensor product of sheaves of modules is defined. -/
def specTilde : ModuleCat.{u} A ⥤ SpecModules A :=
  tilde.functor A

instance : (specTilde A).Additive :=
  inferInstanceAs (tilde.functor A).Additive

instance : PreservesFiniteLimits (specTilde A) :=
  inferInstanceAs (PreservesFiniteLimits (tilde.functor A))

instance : PreservesFiniteColimits (specTilde A) :=
  inferInstanceAs (PreservesFiniteColimits (tilde.functor A))

/-- The functor `X ↦ X~` from `D(A)` to the derived category of modules on `Spec A`. -/
def specDerivedTilde :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (SpecModules A) :=
  (specTilde A).mapDerivedCategory

/-- The functor `X ↦ X~` on derived categories commutes with the shifts. -/
instance instCommShiftSpecDerivedTilde : (specDerivedTilde A).CommShift ℤ :=
  inferInstanceAs ((specTilde A).mapDerivedCategory.CommShift ℤ)

/-- The cohomology of `M~` is quasi-coherent: in degree `j` it is the associated sheaf of the
cohomology module of `M`, since `~` is exact. -/
lemma isQuasicoherent_homology_specDerivedTilde (M : DerivedCategory (ModuleCat.{u} A)) (j : ℤ) :
    ((DerivedCategory.homologyFunctor (SpecModules A) j).obj
      ((specDerivedTilde A).obj M)).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf).prop_of_iso
    ((Stacks.Cohomology.SupportedComplexes.exactFunctorDerivedHomologyIso
      (specTilde A) j).app M).symm
    (inferInstanceAs ((tilde.functor A).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) j).obj M)).IsQuasicoherent)

/-- The associated complex of sheaves of a module `M` in degree `n` is `M~` in degree `n`. -/
def specDerivedTildeSingleIso (n : ℤ) :
    DerivedCategory.singleFunctor (ModuleCat.{u} A) n ⋙ specDerivedTilde A ≅
      specTilde A ⋙ DerivedCategory.singleFunctor (SpecModules A) n :=
  (specTilde A).mapDerivedCategorySingleFunctor n

/-- The derived tensor product of modules on `Spec A` (AxiomMath,
`Stacks.Cohomology.TorAmplitude.derTensor`, Stacks 06YU). An abbreviation, so that AxiomMath's
results on it apply. -/
abbrev specDerivedTensor : DerivedCategory (SpecModules A) ⥤ DerivedCategory (SpecModules A) ⥤
    DerivedCategory (SpecModules A) :=
  (Stacks.Cohomology.TorAmplitude.derTensor (Spec A).toRingedSpace).tensor

instance : (specDerivedTensor A).CommShift₂Int :=
  (Stacks.Cohomology.TorAmplitude.derTensor (Spec A).toRingedSpace).commShift₂

/-- The total tensor product of complexes of modules on `Spec A`.  An abbreviation, so that
Mathlib's instances for `map₂CochainComplex` apply. -/
abbrev specTensorComplex : CochainComplex (SpecModules A) ℤ ⥤ CochainComplex (SpecModules A) ℤ ⥤
    CochainComplex (SpecModules A) ℤ :=
  (sheafTensor.{u, u, u, u, u} (specCommRingSheaf A)).map₂CochainComplex

/-- The canonical morphism to AxiomMath's total tensor complex. -/
def specDerivedTensorToReg :
    DerivedCategory.Q ⋙ specDerivedTensor A ⋙
        (Functor.whiskeringLeft _ _ _).obj DerivedCategory.Q ⟶
      (sheafTensor.{u, u, u, u, u} (specCommRingSheaf A)).map₂HomologicalComplexReg
          (.up ℤ) (.up ℤ) (.up ℤ) ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q :=
  (Stacks.Cohomology.TorAmplitude.derTensor (Spec A).toRingedSpace).curriedToTensor

instance : NatTrans.CommShift₂Int (specDerivedTensorToReg A) :=
  (Stacks.Cohomology.TorAmplitude.derTensor (Spec A).toRingedSpace).toTensorCommShift₂

/-- The canonical morphism `K ⊗ᴸ L ⟶ K ⊗ L` from the derived tensor product of two complexes of
modules on `Spec A` to their total tensor product, natural in both complexes (Stacks 06YU). -/
def specDerivedTensorToTotal :
    DerivedCategory.Q ⋙ specDerivedTensor A ⋙
        (Functor.whiskeringLeft _ _ _).obj DerivedCategory.Q ⟶
      specTensorComplex A ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q :=
  Functor.ofMap₂HomologicalComplexReg _ (specDerivedTensorToReg A)

instance : NatTrans.CommShift₂Int (specDerivedTensorToTotal A) :=
  Functor.instCommShift₂IntOfMap₂HomologicalComplexReg _ _

variable {A} in
private lemma isIso_flipAt_specDerivedTensorToTotal (L : CochainComplex (SpecModules A) ℤ)
    (hL : Stacks.SheafOfModules.KFlat (specCommRingSheaf A) L) :
    IsIso (NatTrans.flipAt (specDerivedTensorToTotal A) L) := by
  refine Functor.isIso_flipAt_ofMap₂HomologicalComplexReg _ _ L fun K ↦ ?_
  have h : ((specDerivedTensorToReg A).app K).app L =
      ((Stacks.Cohomology.TorAmplitude.derTensor (Spec A).toRingedSpace).comparisonRight
        K L hL).hom :=
    (Stacks.Cohomology.TorAmplitude.derTensor (Spec A).toRingedSpace).toTensor_eq_comparisonRight
      K L hL
  rw [h]
  exact Iso.isIso_hom _

/-! ### The associated sheaf of a tensor product -/

instance (n : ℤ) : PreservesColimitsOfShape
      (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) ⁻¹' {n})) (specTilde A) :=
  inferInstanceAs (PreservesColimitsOfShape _ (tilde.functor A))

variable {A} in
private lemma tildeTensorSheafMap_eq {M M' N N' : ModuleCat.{u} A} (f : M ⟶ M') (g : N ⟶ N') :
    tildeTensorSheafMap A f g =
      ((sheafTensor.{u, u, u, u, u} (specCommRingSheaf A)).map
          ((specTilde A).map f)).app ((specTilde A).obj N) ≫
        ((sheafTensor.{u, u, u, u, u} (specCommRingSheaf A)).obj ((specTilde A).obj M')).map
          ((specTilde A).map g) := by
  have key : ((PresheafOfModules.tensorBifunctor.{u, u, u, u, u} (specCommRingSheaf A).obj).map
          (tilde.map f).val).app (tilde N).val ≫
        ((PresheafOfModules.tensorBifunctor.{u, u, u, u, u}
          (specCommRingSheaf A).obj).obj (tilde M').val).map (tilde.map g).val =
      PresheafOfModulesOfCommRing.Monoidal.tensorHom (R := (Spec A).presheaf)
        (tilde.map f).val (tilde.map g).val :=
    (MonoidalCategory.tensorHom_def
      (C := PresheafOfModules.{u} ((Spec A).presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
      (tilde.map f).val (tilde.map g).val).symm
  exact (congrArg (sheafification (specCommRingSheaf A)).map key.symm).trans
    (Functor.map_comp _ _ _)

/-- The isomorphism `(M ⊗_A N)~ ≅ M~ ⊗ N~` (AxiomMath, `tildeTensorIso`, Stacks 01I8), for the
functor `specTilde`. -/
def specTildeTensorIso (M N : ModuleCat.{u} A) :
    (specTilde A).obj (((curriedTensor (ModuleCat.{u} A)).obj M).obj N) ≅
      ((sheafTensor.{u, u, u, u, u} (specCommRingSheaf A)).obj ((specTilde A).obj M)).obj
        ((specTilde A).obj N) :=
  tildeTensorIso A M N

variable {A} in
/-- The isomorphism `(M ⊗_A N)~ ≅ M~ ⊗ N~` is natural in both variables: it is compatible with the
morphisms induced by `f : M ⟶ M'` and `g : N ⟶ N'`. -/
lemma specTildeTensorIso_natural {M M' N N' : ModuleCat.{u} A} (f : M ⟶ M') (g : N ⟶ N') :
    (specTilde A).map (f ⊗ₘ g) ≫ (specTildeTensorIso A M' N').hom =
      (specTildeTensorIso A M N).hom ≫
        ((sheafTensor.{u, u, u, u, u} (specCommRingSheaf A)).map
            ((specTilde A).map f)).app ((specTilde A).obj N) ≫
          ((sheafTensor.{u, u, u, u, u} (specCommRingSheaf A)).obj ((specTilde A).obj M')).map
            ((specTilde A).map g) := by
  rw [← tildeTensorSheafMap_eq]
  exact tildeTensorIso_natural A f g

variable {A} in
/-- The isomorphism `(M ⊗_A N)~ ≅ M~ ⊗ N~` is natural in `M`. -/
lemma specTildeTensorIso_naturality_left {M M' : ModuleCat.{u} A} (f : M ⟶ M')
    (N : ModuleCat.{u} A) :
    (specTilde A).map (((curriedTensor (ModuleCat.{u} A)).map f).app N) ≫
        (specTildeTensorIso A M' N).hom =
      (specTildeTensorIso A M N).hom ≫
        ((sheafTensor.{u, u, u, u, u} (specCommRingSheaf A)).map
          ((specTilde A).map f)).app ((specTilde A).obj N) := by
  have h := specTildeTensorIso_natural f (𝟙 N)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at h
  rwa [MonoidalCategory.tensorHom_id] at h

variable {A} in
/-- The isomorphism `(M ⊗_A N)~ ≅ M~ ⊗ N~` is natural in `N`. -/
lemma specTildeTensorIso_naturality_right (M : ModuleCat.{u} A) {N N' : ModuleCat.{u} A}
    (g : N ⟶ N') :
    (specTilde A).map (((curriedTensor (ModuleCat.{u} A)).obj M).map g) ≫
        (specTildeTensorIso A M N').hom =
      (specTildeTensorIso A M N).hom ≫
        ((sheafTensor.{u, u, u, u, u} (specCommRingSheaf A)).obj ((specTilde A).obj M)).map
          ((specTilde A).map g) := by
  have h := specTildeTensorIso_natural (𝟙 M) g
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at h
  rwa [MonoidalCategory.id_tensorHom] at h

instance (K L : CochainComplex (ModuleCat.{u} A) ℤ) :
    (HomologicalComplex₂.mapBicomplex (specTilde A)
      ((((curriedTensor (ModuleCat.{u} A)).mapBifunctorHomologicalComplex
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L)).HasTotal (ComplexShape.up ℤ) :=
  fun _ ↦ inferInstanceAs (HasCoproduct (C := SpecModules A) _)

/-- The functor `K ↦ K~` on complexes.  An abbreviation, so that the instances of
`mapHomologicalComplex` apply. -/
abbrev specTildeComplex := (specTilde A).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The isomorphism `(K ⊗_A L)~ ≅ K~ ⊗ L~` of total tensor complexes, natural in both complexes. -/
def specTildeTensorComplexIso :
    (curriedTensor (ModuleCat.{u} A)).map₂CochainComplex ⋙ (Functor.whiskeringRight _ _ _).obj
          (specTildeComplex A) ≅
      specTildeComplex A ⋙ specTensorComplex A ⋙
        (Functor.whiskeringLeft _ _ _).obj (specTildeComplex A) :=
  Functor.mapBifunctorTotalBifunctorIso (curriedTensor (ModuleCat.{u} A))
    (sheafTensor.{u, u, u, u, u} (specCommRingSheaf A)) (specTilde A) (specTilde A) (specTilde A)
    (specTildeTensorIso A) specTildeTensorIso_naturality_left specTildeTensorIso_naturality_right

instance : NatTrans.CommShift₂Int (specTildeTensorComplexIso A).hom :=
  Functor.mapBifunctorTotalBifunctorIso_commShift₂ (curriedTensor (ModuleCat.{u} A))
    (sheafTensor.{u, u, u, u, u} (specCommRingSheaf A)) (specTilde A) (specTilde A) (specTilde A)
    (specTildeTensorIso A) specTildeTensorIso_naturality_left specTildeTensorIso_naturality_right

/-! ### The derived tensor product -/

/-- Every complex `K` of `A`-modules has a quasi-isomorphism `L ⟶ K` from a complex `L` with the
following two properties: the derived tensor product with `L` is the total tensor product with `L`,
for every complex of `A`-modules in the other variable, and the same holds for `L~` and every
complex of modules on `Spec A`. -/
lemma exists_resolution_isIso_flipAt (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    ∃ (L : CochainComplex (ModuleCat.{u} A) ℤ) (s : L ⟶ K), QuasiIso s ∧
      IsIso (NatTrans.flipAt (derivedTensorToTotalBifunctor A) L) ∧
        IsIso (NatTrans.flipAt (specDerivedTensorToTotal A) ((specTildeComplex A).obj L)) := by
  obtain ⟨L, s, hL, hs⟩ := OneSided.exists_kFlat_quasiIso A K
  exact ⟨L, s, hs, isIso_flipAt_derivedTensorToTotalBifunctor L hL,
    isIso_flipAt_specDerivedTensorToTotal _ (kFlat_tilde L hL)⟩

/-- The isomorphism `(X ⊗ᴸ_A Y)~ ≅ X~ ⊗ᴸ Y~` for `Y` in `D(A)`, natural in `X` in `D(A)`. -/
def tildeDerivedTensorIso (Y : DerivedCategory (ModuleCat.{u} A)) :
    (canonicalDerivedTensorProductFunctor A).flip.obj Y ⋙ specDerivedTilde A ≅
      specDerivedTilde A ⋙
        (specDerivedTensor A).flip.obj ((specDerivedTilde A).obj Y) :=
  DerivedCategory.bifunctorTransportIso (derivedTensorToTotalBifunctor A)
    (specDerivedTensorToTotal A) (specTilde A).mapDerivedCategoryFactors
    (specTildeTensorComplexIso A) (exists_resolution_isIso_flipAt A) Y

/-- The isomorphism `(X ⊗ᴸ_A Y)~ ≅ X~ ⊗ᴸ Y~` commutes with the shifts of `X`. -/
instance instCommShiftTildeDerivedTensorIsoHom (Y : DerivedCategory (ModuleCat.{u} A)) :
    NatTrans.CommShift (tildeDerivedTensorIso A Y).hom ℤ :=
  DerivedCategory.instCommShiftBifunctorTransportIsoHom (derivedTensorToTotalBifunctor A)
    (specDerivedTensorToTotal A) (specTilde A).mapDerivedCategoryFactors
    (specTildeTensorComplexIso A) (exists_resolution_isIso_flipAt A) Y

/-- The isomorphism `(X ⊗ᴸ_A Y)~ ≅ X~ ⊗ᴸ Y~` is natural in `Y`. -/
lemma tildeDerivedTensorIso_naturality {Y Y' : DerivedCategory (ModuleCat.{u} A)} (f : Y ⟶ Y') :
    Functor.whiskerRight ((canonicalDerivedTensorProductFunctor A).flip.map f)
        (specDerivedTilde A) ≫ (tildeDerivedTensorIso A Y').hom =
      (tildeDerivedTensorIso A Y).hom ≫ Functor.whiskerLeft (specDerivedTilde A)
        ((specDerivedTensor A).flip.map ((specDerivedTilde A).map f)) :=
  DerivedCategory.bifunctorTransportIso_naturality _ _ _ _ _ f

end AlgebraicGeometry
