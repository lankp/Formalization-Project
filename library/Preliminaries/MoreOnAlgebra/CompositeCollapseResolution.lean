/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/CompositeCollapseResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedPostcomposeIndexing
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses

/-!
# The derived functors of a composite, on injective resolutions

Let `A` be acyclic for a left exact functor `G` that takes injective objects to `T`-acyclic ones.
Then `Rⁿ(G ⋙ T)(A)` is isomorphic to `Rⁿ T(G A)`. This file computes the composite of `Rⁿ T(η)`, for
a morphism `η : Z ⟶ G A`, with the inverse of this isomorphism on injective resolutions.

## Main results

* `DCAG.RightDerivedComp.isoRightDerivedObj_inv_comp_map_comp_objIsoOfAcyclicImage_inv`: the
  composite is the cohomology of `T(γ)`, for a map `γ` of the resolutions that lifts `η`.
* `DCAG.RightDerivedComp.isoRightDerivedObj_inv_comp_rightDerivedCompIso_hom_app`: the isomorphism
  `Rⁿ(F ⋙ G) ≅ Rⁿ F ⋙ G` for an exact functor `G`, on an injective resolution.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.RightDerivedComp

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [HasInjectiveResolutions C] [EnoughInjectives D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] (T : D ⥤ E) [T.Additive]
  [PreservesFiniteLimits T]

omit [HasInjectiveResolutions C] [G.Additive] [PreservesFiniteLimits G] in
/-- The isomorphism `CategoryTheory.InjectiveResolution.isoRightDerivedObjOfQuasiIso`, followed by
the cohomology of `F(β)`, is the isomorphism on the injective resolution. -/
theorem isoRightDerivedObjOfQuasiIso_hom_comp {F : D ⥤ E} [F.Additive] (P : ObjectProperty D)
    (hI₁ : ∀ Y : D, ∃ (Z : D) (_ : P Z) (i : Y ⟶ Z), Mono i)
    (hI₂ : ∀ S : ShortComplex D, S.ShortExact → P S.X₁ → P S.X₂ →
      P S.X₃ ∧ (S.map F).ShortExact)
    {X : D} (J : InjectiveResolution X) {K : CochainComplex D ℕ}
    (ε : (CochainComplex.single₀ D).obj X ⟶ K) [QuasiIso ε] (β : K ⟶ J.cocomplex)
    (hβ : ε ≫ β = J.ι) (hIK : ∀ n, P (K.X n)) (hIJ : ∀ n, P (J.cocomplex.X n)) (n : ℕ) :
    (InjectiveResolution.isoRightDerivedObjOfQuasiIso F P hI₁ hI₂ J ε β hβ hIK hIJ n).hom ≫
        (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n).map
          ((F.mapHomologicalComplex _).map β) =
      (J.isoRightDerivedObj F n).hom := by
  have hi := InjectiveResolution.isIso_homologyMap_map_of_desc F P hI₁ hI₂ J ε β hβ hIK hIJ n
  exact (Category.assoc _ _ _).trans <|
    (congrArg _ (@IsIso.inv_hom_id _ _ _ _ _ hi)).trans (Category.comp_id _)

omit [PreservesFiniteLimits G] in
/-- For a `G`-acyclic object `A` with injective resolution `J`, the isomorphism of `Hⁿ(T(G(J)))`
with `Rⁿ T(G A)` is the cohomology of `T(δ)`, for the lift `δ` of the identity to a resolution of
`G A`. -/
private lemma isoRightDerivedObjOfAcyclic_hom_comp {A : C}
    (hGT : ∀ Z : C, Injective Z → acyclic T (G.obj Z)) [QuasiIso (mapι G (injectiveResolution A))]
    (n : ℕ) :
    (isoRightDerivedObjOfAcyclic T (mapι G (injectiveResolution A))
        (fun q ↦ hGT _ ((injectiveResolution A).injective q)) n).hom ≫
        (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n).map
          ((T.mapHomologicalComplex _).map (descOfResolution (mapι G (injectiveResolution A))
            (injectiveResolution (G.obj A)))) =
      ((injectiveResolution (G.obj A)).isoRightDerivedObj T n).hom :=
  isoRightDerivedObjOfQuasiIso_hom_comp (acyclic T) (exists_mono_acyclic T)
    (fun S hS h₁ h₂ ↦ acyclic_shortExact T S hS h₁ h₂) _ (mapι G (injectiveResolution A)) _
    (comp_descOfResolution _ _) (fun q ↦ hGT _ ((injectiveResolution A).injective q))
    (fun q ↦ have := (injectiveResolution (G.obj A)).injective q; acyclic_of_injective T _) n

/-- Let `A` be `G`-acyclic, let `G` take injective objects to `T`-acyclic ones, and let
`η : Z ⟶ G A`. Let `I` be an injective resolution of `Z` and `J` the chosen one of `A`, and let
`γ : I ⟶ G(J)` lift `η`. Then `Rⁿ T(η)`, followed by the inverse of
`DCAG.RightDerivedComp.objIsoOfAcyclicImage`, is the cohomology of `T(γ)`. -/
theorem isoRightDerivedObj_inv_comp_map_comp_objIsoOfAcyclicImage_inv {A : C}
    (hA : ∀ n, 0 < n → IsZero ((G.rightDerived n).obj A))
    (hGT : ∀ Z : C, Injective Z → acyclic T (G.obj Z))
    {Z : D} (I : InjectiveResolution Z) (η : Z ⟶ G.obj A)
    (γ : I.cocomplex ⟶ (G.mapHomologicalComplex _).obj (injectiveResolution A).cocomplex)
    (hγ : I.ι.f 0 ≫ γ.f 0 = η ≫ G.map ((injectiveResolution A).ι.f 0)) (n : ℕ) :
    (I.isoRightDerivedObj T n).inv ≫ (T.rightDerived n).map η ≫
        (objIsoOfAcyclicImage G T hA hGT n).inv =
      (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n).map
          ((T.mapHomologicalComplex _).map γ) ≫
        ((injectiveResolution A).isoRightDerivedObj (G ⋙ T) n).inv := by
  have : QuasiIso (mapι G (injectiveResolution A)) := quasiIso_mapι G (injectiveResolution A) hA
  let K := injectiveResolution (G.obj A)
  let δ := descOfResolution (mapι G (injectiveResolution A)) K
  have hδ : mapι G (injectiveResolution A) ≫ δ = K.ι :=
    comp_descOfResolution (mapι G (injectiveResolution A)) K
  have hδ₀ : G.map ((injectiveResolution A).ι.f 0) ≫ δ.f 0 = K.ι.f 0 := by
    simpa using HomologicalComplex.congr_hom hδ 0
  have hφ : I.ι.f 0 ≫ (γ ≫ δ).f 0 = η ≫ K.ι.f 0 := by
    rw [HomologicalComplex.comp_f, ← Category.assoc, hγ]
    exact (Category.assoc _ _ _).trans (congrArg (η ≫ ·) hδ₀)
  have hnat := InjectiveResolution.isoRightDerivedObj_hom_naturality η I K (γ ≫ δ) hφ T n
  let X := isoRightDerivedObjOfAcyclic T (mapι G (injectiveResolution A))
    (fun q ↦ hGT _ ((injectiveResolution A).injective q)) n
  have hX : X.hom ≫ (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n).map
      ((T.mapHomologicalComplex _).map δ) = (K.isoRightDerivedObj T n).hom :=
    isoRightDerivedObjOfAcyclic_hom_comp G T hGT n
  have : IsIso (X.hom ≫ (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n).map
      ((T.mapHomologicalComplex _).map δ)) := hX ▸ inferInstance
  have := IsIso.of_isIso_comp_left X.hom ((HomologicalComplex.homologyFunctor E
    (ComplexShape.up ℕ) n).map ((T.mapHomologicalComplex _).map δ))
  rw [show (objIsoOfAcyclicImage G T hA hGT n).inv =
      X.hom ≫ ((injectiveResolution A).isoRightDerivedObj (G ⋙ T) n).inv from rfl,
    ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono ((HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n).map
      ((T.mapHomologicalComplex _).map δ)), Category.assoc, Category.assoc, hX, hnat,
    Iso.inv_hom_id_assoc, Functor.comp_map, Functor.map_comp, Functor.map_comp]

section PostCompose

variable {C D D' : Type*} [Category* C] [Category* D] [Category* D'] [Abelian C] [Abelian D]
  [Abelian D'] [EnoughInjectives C] (F : C ⥤ D) [F.Additive] (G : D ⥤ D') [G.Additive]
  [G.PreservesHomology]

/-- Let `G` be exact and let `J` be the chosen injective resolution of `X`. On `J`, the isomorphism
of `Rⁿ(F ⋙ G)(X)` with `G(Rⁿ F(X))` is that of `Hⁿ(G(F(J)))` with `G(Hⁿ(F(J)))`. -/
theorem isoRightDerivedObj_inv_comp_rightDerivedCompIso_hom_app (n : ℕ) (X : C) :
    ((injectiveResolution X).isoRightDerivedObj (F ⋙ G) n).inv ≫
        (F.rightDerivedCompIso G n).hom.app X =
      (DCAG.DerivedIndexing.mapExactHomologyIso G
          ((F.mapHomologicalComplex _).obj (injectiveResolution X).cocomplex) n).hom ≫
        G.map ((injectiveResolution X).isoRightDerivedObj F n).inv := by
  have hq := DCAG.DerivedIndexing.mapHomotopyCategoryHomologyIso_hom_app_quotient G
    ((F.mapHomologicalComplex _).obj (injectiveResolution X).cocomplex) n
  rw [DCAG.DerivedIndexing.rightDerivedCompIso_hom_app,
    DCAG.DerivedIndexing.isoRightDerivedObj_injectiveResolution_inv,
    DCAG.DerivedIndexing.isoRightDerivedObj_injectiveResolution_inv]
  exact (congrArg (_ ≫ ·) hq).trans (Iso.inv_hom_id_app_assoc _ _ _)

end PostCompose

end DCAG.RightDerivedComp
