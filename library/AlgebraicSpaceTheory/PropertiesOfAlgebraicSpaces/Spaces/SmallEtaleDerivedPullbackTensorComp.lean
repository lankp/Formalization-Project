/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedPullbackTensorComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedToposHomIsoTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackKFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension

/-!
# The derived pullback of a derived tensor product and composition

For a morphism $f$ of algebraic spaces there is an isomorphism $Lf^*(M \otimes^L N) \cong Lf^*M
\otimes^L Lf^*N$. These isomorphisms are compatible with $Lf^* Lg^* \cong L(g \circ f)^*$ and with
commutative squares.

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_comp`: the compatibility with
  composition.
* `AlgebraicGeometry.Space.tensorComparisonCompatible_smallEtaleDerivedPullbackTensorIso`: the
  compatibility with commutative squares.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
-/

public section

open CategoryTheory
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y Z : AlgebraicSpaces B S hS}

/-- The isomorphism $Lh^*(M \otimes^L N) \cong Lh^*M \otimes^L Lh^*N$ is compatible with the
identification of the composite of the morphisms of ringed topoi of $f$ and $g$ with that of $g
\circ f$. -/
theorem derivedPullbackTensorIso_pullbackModulesCompTransport (f : X ⟶ Y) (g : Y ⟶ Z) :
    Functor.whiskerLeft (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Z))
          (derivedPullbackIsoOfPullbackModulesIso
            (RingedToposHom.pullbackModulesIsoOfNatIso (smallEtaleRingedToposHomComp B S hS f g)
              (smallEtaleRingedToposHom B S hS (f ≫ g)) (smallToposMorphismTypeUComp B S hS f g)
              (smallEtaleRingedToposHom_comp_fSharpRing B S hS f g))).hom ≫
        (derivedPullbackTensorIso (smallEtaleRingedToposHom B S hS (f ≫ g))
          (smallEtaleDerivedTensorProduct B S hS X) (smallEtaleDerivedTensorProduct B S hS Z)).hom =
      (derivedPullbackTensorIso (smallEtaleRingedToposHomComp B S hS f g)
          (smallEtaleDerivedTensorProduct B S hS X) (smallEtaleDerivedTensorProduct B S hS Z)).hom ≫
        Functor.whiskerRight (NatTrans.prod
          (derivedPullbackIsoOfPullbackModulesIso
            (RingedToposHom.pullbackModulesIsoOfNatIso (smallEtaleRingedToposHomComp B S hS f g)
              (smallEtaleRingedToposHom B S hS (f ≫ g)) (smallToposMorphismTypeUComp B S hS f g)
              (smallEtaleRingedToposHom_comp_fSharpRing B S hS f g))).hom
          (derivedPullbackIsoOfPullbackModulesIso
            (RingedToposHom.pullbackModulesIsoOfNatIso (smallEtaleRingedToposHomComp B S hS f g)
              (smallEtaleRingedToposHom B S hS (f ≫ g)) (smallToposMorphismTypeUComp B S hS f g)
              (smallEtaleRingedToposHom_comp_fSharpRing B S hS f g))).hom)
          (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X)) :=
  derivedPullbackTensorIso_pullbackModulesIsoOfNatIso (smallEtaleRingedToposHomComp B S hS f g)
    (smallEtaleRingedToposHom B S hS (f ≫ g)) (smallToposMorphismTypeUComp B S hS f g)
    (smallEtaleRingedToposHom_comp_fSharpRing B S hS f g)
    (smallEtaleDerivedTensorProduct B S hS X) (smallEtaleDerivedTensorProduct B S hS Z)

/-- If natural transformations $c$ and $t$ of functors are compatible with tensor products, so is
their composite. -/
private lemma comp_law_comp_transport {CZ CY CX : Type*} [Category CZ] [Category CY]
    [Category CX] {TZ : CZ × CZ ⥤ CZ} {TY : CY × CY ⥤ CY} {TX : CX × CX ⥤ CX}
    {Lg : CZ ⥤ CY} {Lf : CY ⥤ CX} {Lc Lχ : CZ ⥤ CX}
    (cmp : Lg ⋙ Lf ⟶ Lc) (tr : Lc ⟶ Lχ) (αg : TZ ⋙ Lg ⟶ Lg.prod Lg ⋙ TY)
    (αf : TY ⋙ Lf ⟶ Lf.prod Lf ⋙ TX) (αc : TZ ⋙ Lc ⟶ Lc.prod Lc ⋙ TX)
    (αχ : TZ ⋙ Lχ ⟶ Lχ.prod Lχ ⋙ TX)
    (h₁ : Functor.whiskerLeft TZ cmp ≫ αc =
      Functor.whiskerRight αg Lf ≫ Functor.whiskerLeft (Lg.prod Lg) αf ≫
        Functor.whiskerRight (NatTrans.prod cmp cmp) TX)
    (h₂ : Functor.whiskerLeft TZ tr ≫ αχ = αc ≫ Functor.whiskerRight (NatTrans.prod tr tr) TX) :
    Functor.whiskerLeft TZ (cmp ≫ tr) ≫ αχ =
      Functor.whiskerRight αg Lf ≫ Functor.whiskerLeft (Lg.prod Lg) αf ≫
        Functor.whiskerRight (NatTrans.prod (cmp ≫ tr) (cmp ≫ tr)) TX := by
  ext x
  have e₁ := NatTrans.congr_app h₁ x
  have e₂ := NatTrans.congr_app h₂ x
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj] at e₁ e₂ ⊢
  rw [Category.assoc, e₂, ← Category.assoc, e₁]
  simp only [Category.assoc, ← Functor.map_comp]
  exact congrArg (fun φ ↦ _ ≫ _ ≫ TX.map φ) (prod_comp _ _)

/-- The isomorphisms $Lf^*(M \otimes^L N) \cong Lf^*M \otimes^L Lf^*N$ are compatible with $Lf^*
Lg^* \cong L(g \circ f)^*$ ([Stacks, Tag 07A4]). -/
theorem smallEtaleDerivedPullbackTensorIso_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    Functor.whiskerLeft (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Z))
          (smallEtaleDerivedModulePullbackCompIso B S hS f g).hom ≫
        (smallEtaleDerivedPullbackTensorIso (f ≫ g)).hom =
      Functor.whiskerRight (smallEtaleDerivedPullbackTensorIso g).hom
          (smallEtaleDerivedModulePullback B S hS f) ≫
        Functor.whiskerLeft ((smallEtaleDerivedModulePullback B S hS g).prod
            (smallEtaleDerivedModulePullback B S hS g))
          (smallEtaleDerivedPullbackTensorIso f).hom ≫
        Functor.whiskerRight
          (NatTrans.prod (smallEtaleDerivedModulePullbackCompIso B S hS f g).hom
            (smallEtaleDerivedModulePullbackCompIso B S hS f g).hom)
          (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X)) :=
  comp_law_comp_transport _ _ _ _ _ _
    (derivedPullbackTensorIso_comp (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g) (smallEtaleDerivedTensorProduct B S hS X)
      (smallEtaleDerivedTensorProduct B S hS Y) (smallEtaleDerivedTensorProduct B S hS Z))
    (derivedPullbackTensorIso_pullbackModulesCompTransport f g)

/-- An identification of two functors may be moved from one side of a square to the other. -/
private lemma squareCompositeIso_eqToIso {S T S' T' : Type*} [Category S] [Category T]
    [Category S'] [Category T'] {Lg : S ⥤ S'} {Lf' : S' ⥤ T'} {Lf : S ⥤ T} {Lg' : T ⥤ T'}
    {ι : Type*} (Φ : ι → (S ⥤ T')) {a b : ι} (e : b = a) (c₁ : Lg ⋙ Lf' ≅ Φ a)
    (c₂ : Lf ⋙ Lg' ≅ Φ b) :
    DCAG.AffineProjectionFormula.squareCompositeIso c₁ (c₂ ≪≫ eqToIso (congrArg Φ e)) =
      DCAG.AffineProjectionFormula.squareCompositeIso (c₁ ≪≫ eqToIso (congrArg Φ e.symm)) c₂ := by
  subst e
  simp only [DCAG.AffineProjectionFormula.squareCompositeIso, eqToIso_refl, Iso.trans_refl]

/-- The compatibility of a square with tensor products does not change if an identification of two
functors is moved from one side of the square to the other. -/
private lemma tensorComparisonCompatible_of_eqToIso {S T S' T' : Type*} [Category S]
    [Category T] [Category S'] [Category T'] {Lg : S ⥤ S'} {Lf' : S' ⥤ T'} {Lf : S ⥤ T}
    {Lg' : T ⥤ T'} {ι : Type*} (Φ : ι → (S ⥤ T')) {a b : ι} (e : b = a) (c₁ : Lg ⋙ Lf' ≅ Φ a)
    (c₂ : Lf ⋙ Lg' ≅ Φ b) (A : S × S ⥤ S) (A' : S' × S' ⥤ S') (B : T × T ⥤ T)
    (B' : T' × T' ⥤ T') (αf : A ⋙ Lf ⟶ Lf.prod Lf ⋙ B) (αf' : A' ⋙ Lf' ⟶ Lf'.prod Lf' ⋙ B')
    (αg : A ⋙ Lg ⟶ Lg.prod Lg ⋙ A') (αg' : B ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ B') (M N : S)
    (h : DCAG.AffineProjectionFormula.TensorComparisonCompatible
      (c₁ ≪≫ eqToIso (congrArg Φ e.symm)) c₂ A A' B B' αf αf' αg αg' M N) :
    DCAG.AffineProjectionFormula.TensorComparisonCompatible c₁
      (c₂ ≪≫ eqToIso (congrArg Φ e)) A A' B B' αf αf' αg αg' M N := by
  unfold DCAG.AffineProjectionFormula.TensorComparisonCompatible at h ⊢
  rw [squareCompositeIso_eqToIso Φ e c₁ c₂]
  exact h

variable {X' Y' : AlgebraicSpaces B S hS}

/-- For a commutative square $f \circ g' = g \circ f'$ of algebraic spaces, the isomorphisms $Lh^*(M
\otimes^L N) \cong Lh^*M \otimes^L Lh^*N$ for the four sides are compatible. -/
theorem tensorComparisonCompatible_smallEtaleDerivedPullbackTensorIso
    (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g)
    (M N : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) :
    DCAG.AffineProjectionFormula.TensorComparisonCompatible
      (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
      (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' w)
      (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Y))
      (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Y'))
      (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X))
      (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X'))
      (smallEtaleDerivedPullbackTensorIso f).hom (smallEtaleDerivedPullbackTensorIso f').hom
      (smallEtaleDerivedPullbackTensorIso g).hom (smallEtaleDerivedPullbackTensorIso g').hom
      M N := by
  refine tensorComparisonCompatible_of_eqToIso (fun f ↦ smallEtaleDerivedModulePullback B S hS f) w
    (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
    (smallEtaleDerivedModulePullbackCompIso B S hS g' f) _ _ _ _ _ _ _ _ M N ?_
  exact DCAG.Cohomology.DerivedProjectionFormula.tensorComparisonCompatible_of_comparisonSquare
    _ _ _ _ _ _ _ _
    (DCAG.Cohomology.DerivedRelativeCupProduct.comparisonCompatibleWithSquare_of_composition_laws
      _ _ _ _ _ _ _ _ (fun f ↦ smallEtaleDerivedModulePullback B S hS f)
      (fun k ↦ (smallEtaleDerivedPullbackTensorIso k).hom) w.symm
      (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
      (smallEtaleDerivedModulePullbackCompIso B S hS g' f) _ rfl
      (smallEtaleDerivedPullbackTensorIso_comp f' g)
      (smallEtaleDerivedPullbackTensorIso_comp g' f)) M N

end AlgebraicGeometry.Space
