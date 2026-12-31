/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ProperFlatPerfection/FlatModuleTorDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.PerfectMorphism.MayerVietorisTorDimension
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.MoreOnFlatness.Etale.FlatFiniteTypeModules
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso

/-!
# The Tor dimension of the direct image of a flat module

Let `g : Y ⟶ W` be a morphism of schemes with `W` affine and `Y` quasi-compact and quasi-separated,
and `𝒢` a quasi-coherent `𝒪_Y`-module flat over `W`. Then `Rg_*𝒢` has finite Tor dimension.

## Main results

* `AlgebraicGeometry.hasTorAmplitude_schemeDerivedPushforward_single_of_isAffine`: if `Y` is affine,
  `Rg_*𝒢` has Tor amplitude in `[0, 0]`.
* `AlgebraicGeometry.hasFiniteTorDimension_schemeDerivedPushforward_single_of_isFlatOver`: the
  statement above.

## References

* [Stacks Project, Tag 0B91](https://stacks.math.columbia.edu/tag/0B91)
* [Stacks Project, Tag 08EV](https://stacks.math.columbia.edu/tag/08EV)
* [Stacks Project, Tag 0DJQ](https://stacks.math.columbia.edu/tag/0DJQ)
* [Stacks Project, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)
* [Stacks Project, Tag 08HZ](https://stacks.math.columbia.edu/tag/08HZ)
* [Stacks Project, Tag 0A9F](https://stacks.math.columbia.edu/tag/0A9F)
* [Stacks Project, Tag 08E9](https://stacks.math.columbia.edu/tag/08E9)
* [Stacks Project, Tag 01U4](https://stacks.math.columbia.edu/tag/01U4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology.TorAmplitude

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

/-- Let `φ : R ⟶ S` be a ring map and `M` an `S`-module flat over `R`. Then `R(Spec φ)_*M~` has Tor
amplitude in `[0, 0]`. -/
theorem hasTorAmplitude_schemeDerivedPushforward_tildeSingle_of_flat {R S : CommRingCat.{u}}
    (φ : R ⟶ S) (M : ModuleCat.{u} S)
    (hM : Module.Flat R ((ModuleCat.restrictScalars φ.hom).obj M)) :
    HasTorAmplitude (Spec R).toRingedSpace
      ((schemeDerivedPushforward (Spec.map φ)).obj
        (DerivedCategory.Q.obj (((tilde.functor S).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
            ((HomologicalComplex.single (ModuleCat.{u} S) (ComplexShape.up ℤ) 0).obj M))))
      0 0 := by
  refine HasTorAmplitude.of_iso (X := (Spec R).toRingedSpace)
    ((hasTorAmplitude_tilde_iff _ 0 0).2 ?_)
    (affinePushforwardTildeDerivedObjIsoMapDerivedCategory φ _)
  rw [DCAG.TorAmplitude.hasTorAmplitudeCanonical_iff_hasFlatRepresentative]
  refine ⟨((ModuleCat.restrictScalars φ.hom).mapHomologicalComplex _).obj
    ((HomologicalComplex.single _ _ 0).obj M), ?_, ?_, ?_,
    ⟨(ModuleCat.restrictScalars φ.hom).mapDerivedCategoryFactors.app _⟩⟩
  · intro i
    by_cases hi : i = 0
    · subst hi
      exact Module.Flat.of_linearEquiv ((ModuleCat.restrictScalars φ.hom).mapIso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M)).toLinearEquiv
    · have hz : IsZero ((ModuleCat.restrictScalars φ.hom).obj
          (((HomologicalComplex.single (ModuleCat.{u} S) (ComplexShape.up ℤ) 0).obj M).X i)) :=
        Functor.map_isZero _ (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)
      have := (ModuleCat.isZero_iff_subsingleton.1 hz)
      change Module.Flat R ((ModuleCat.restrictScalars φ.hom).obj
          (((HomologicalComplex.single (ModuleCat.{u} S) (ComplexShape.up ℤ) 0).obj M).X i))
      infer_instance
  · infer_instance
  · infer_instance

/-- Let `h : Z ⟶ W` be a morphism of affine schemes and `B` a quasi-coherent `𝒪_Z`-module flat over
`W`. Then `Rh_*B` has Tor amplitude in `[0, 0]`. -/
theorem hasTorAmplitude_schemeDerivedPushforward_single_of_isAffine {Z W : Scheme.{u}}
    [IsAffine Z] [IsAffine W] (h : Z ⟶ W) (B : Z.Modules) [B.IsQuasicoherent]
    (hB : IsFlatOver h.toLRSHom.toShHom B) :
    HasTorAmplitude W.toRingedSpace
      ((schemeDerivedPushforward h).obj ((DerivedCategory.singleFunctor Z.Modules 0).obj B))
      0 0 := by
  have hle : (⊤ : Z.Opens) ≤ h ⁻¹ᵁ ⊤ := by simp
  let N : ModuleCat.{u} Γ(Z, ⊤) := ModuleCat.of Γ(Z, ⊤) Γ(B, ⊤)
  have h12 := (isFlatOver_tfae h B).out 1 2
  have hflat : Module.Flat Γ(W, ⊤)
      ((ModuleCat.restrictScalars (h.appLE ⊤ ⊤ hle).hom).obj N) :=
    h12.mp hB ⊤ (isAffineOpen_top Z) ⊤ (isAffineOpen_top W) hle
  let eB : (Scheme.Modules.restrictFunctor Z.isoSpec.inv).obj B ≅ tilde N :=
    (Scheme.Modules.restrictFunctorCongr (IsAffineOpen.fromSpec_top (X := Z)).symm).app B ≪≫
      (DCAG.Modules.tildeIsoRestrictFromSpec B (isAffineOpen_top Z)).symm
  let hTZ : (Scheme.Modules.restrictFunctor Z.isoSpec.inv).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor Z.Modules 0).obj B) ≅
      DerivedCategory.Q.obj (((tilde.functor Γ(Z, ⊤)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single (ModuleCat.{u} Γ(Z, ⊤)) (ComplexShape.up ℤ) 0).obj N)) :=
    ((Scheme.Modules.restrictFunctor Z.isoSpec.inv).mapDerivedCategorySingleFunctor 0).app B ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso eB ≪≫
      (DerivedCategory.singleFunctorIsoCompQ _ 0).app (tilde N) ≪≫
      DerivedCategory.Q.mapIso
        ((HomologicalComplex.singleMapHomologicalComplex (tilde.functor Γ(Z, ⊤))
          (ComplexShape.up ℤ) 0).app N).symm
  refine (hasTorAmplitude_restrictFunctor_iso_iff W.isoSpec.symm _ 0 0).1 ?_
  exact HasTorAmplitude.of_iso (X := (Spec Γ(W, ⊤)).toRingedSpace)
    (hasTorAmplitude_schemeDerivedPushforward_tildeSingle_of_flat (h.appLE ⊤ ⊤ hle) N hflat)
    (schemeDerivedPushforwardRestrictOpenIso h W.isoSpec.inv (Spec.map (h.appLE ⊤ ⊤ hle))
      Z.isoSpec.inv (isPullback_isoSpec h hle) _ ≪≫
      (schemeDerivedPushforward (Spec.map (h.appLE ⊤ ⊤ hle))).mapIso hTZ)

/-- In a distinguished triangle `K ⟶ L ⟶ M ⟶ K⟦1⟧` in which `L` has Tor amplitude in
`[a + 1, b + 1]` and `M` in `[a, b]`, so has `K` in `[a + 1, b + 1]`. -/
private theorem hasTorAmplitude_of_distinguished_of_eq {X : RingedSpace.{u}}
    {T : Pretriangulated.Triangle (DerivedCategory (Modules X))}
    (hT : T ∈ Pretriangulated.distinguishedTriangles)
    {K L M : DerivedCategory (Modules X)} (h₁ : T.obj₁ = K) (h₂ : T.obj₂ = L)
    (h₃ : T.obj₃ = M) {a b : ℤ} (hL : HasTorAmplitude X L (a + 1) (b + 1))
    (hM : HasTorAmplitude X M a b) : HasTorAmplitude X K (a + 1) (b + 1) := by
  subst h₁ h₂ h₃
  exact hasTorAmplitude_obj₁ T hT a b hL hM

open DCAG.SchemeCohomology (hom) in
open DCAG.Cohomology.RelativeMayerVietoris in
/-- Let `Z = U ∪ V` be an open cover. If the derived direct images of `B` from `U`, `V` and `U ∩ V`
have finite Tor dimension, so has that from `Z`. -/
theorem hasFiniteTorDimension_derivedPushforward_of_twoOpenCover {Z W : Scheme.{u}}
    (G : Z ⟶ W) (U V : Z.Opens) (hUV : U ⊔ V = ⊤) (B : DerivedCategory Z.Modules)
    (hU : HasFiniteTorDimension W.toRingedSpace
      ((canonicalRightDerived (restrictedPushforwardAlong (hom G) (hom U.ι))).obj B))
    (hV : HasFiniteTorDimension W.toRingedSpace
      ((canonicalRightDerived (restrictedPushforwardAlong (hom G) (hom V.ι))).obj B))
    (hUV' : HasFiniteTorDimension W.toRingedSpace
      ((canonicalRightDerived (restrictedPushforwardAlong (hom G) (hom (U ⊓ V).ι))).obj B)) :
    HasFiniteTorDimension W.toRingedSpace ((schemeDerivedPushforward G).obj B) := by
  obtain ⟨a₂, b₂, h₂⟩ := hasFiniteTorDimension_biprod.{u, u + 1} (X := W.toRingedSpace)
    ((canonicalRightDerived (restrictedPushforwardAlong (hom G) (hom U.ι))).obj B)
    ((canonicalRightDerived (restrictedPushforwardAlong (hom G) (hom V.ι))).obj B) hU hV
  obtain ⟨a₃, b₃, h₃⟩ := hUV'
  have hT := canonicalPushforwardTriangle_distinguished (hom G) (hom U.ι) (hom V.ι)
    (hom (U ⊓ V).ι) (range_hom_opensι_union U V hUV) (range_hom_opensι_inter U V) B
  exact ⟨min (a₂ - 1) a₃ + 1, max (b₂ - 1) b₃ + 1, hasTorAmplitude_of_distinguished_of_eq hT
    (canonicalPushforwardTriangle_obj₁ ..) (canonicalPushforwardTriangle_obj₂ ..)
    (canonicalPushforwardTriangle_obj₃ ..)
    (HasTorAmplitude.mono.{u, u + 1} h₂
      (add_le_of_le_sub_right (min_le_left _ _)) (sub_le_iff_le_add.1 (le_max_left _ _)))
    (HasTorAmplitude.mono.{u, u + 1} h₃ (min_le_right _ _) (le_max_right _ _))⟩

/-- The restriction to an open subscheme of a module flat over the base is flat over the base. -/
theorem isFlatOver_restrict_ι {P T : Scheme.{u}} (h : P ⟶ T) (V : P.Opens) (G : P.Modules)
    (hG : IsFlatOver h.toLRSHom.toShHom G) :
    IsFlatOver (V.ι ≫ h).toLRSHom.toShHom (G.restrict V.ι) := by
  refine (isFlatOver_iff_of_iso _
    ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app G)).2 fun p ↦ ?_
  exact (isFlatOverAt_pullback_ι_iff h V G p).2 (hG _)

/-- Let `g : Y ⟶ W` be a morphism of schemes with `W` affine and `Y` quasi-compact and
quasi-separated, and `B` a quasi-coherent `𝒪_Y`-module flat over `W`. Then `Rg_*B` has finite Tor
dimension. See also [SGA, 6 0 3.1]. -/
theorem hasFiniteTorDimension_schemeDerivedPushforward_single_of_isFlatOver
    {Y W : Scheme.{u}} [IsAffine W] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (g : Y ⟶ W) (B : Y.Modules) [B.IsQuasicoherent]
    (hB : IsFlatOver g.toLRSHom.toShHom B) :
    HasFiniteTorDimension W.toRingedSpace
      ((schemeDerivedPushforward g).obj ((DerivedCategory.singleFunctor Y.Modules 0).obj B)) := by
  set P : ∀ Z : Scheme.{u}, (Z ⟶ Y) → Prop := fun Z jZ ↦
    ∀ B : Z.Modules, B.IsQuasicoherent → IsFlatOver (jZ ≫ g).toLRSHom.toShHom B →
      HasFiniteTorDimension W.toRingedSpace ((schemeDerivedPushforward (jZ ≫ g)).obj
        ((DerivedCategory.singleFunctor Z.Modules 0).obj B))
  have hP : P Y (𝟙 Y) := by
    refine DCAG.AlgebraicGeometry.InductionPrinciple.induction_isOpenImmersion P ?_ ?_
    · intro Z _ _ _ jZ _ B hqcB hflB
      exact ⟨0, 0, hasTorAmplitude_schemeDerivedPushforward_single_of_isAffine (jZ ≫ g) B hflB⟩
    · intro Z _ _ jZ _ U V hUV hPU hPV hPUV B hqcB hflB
      have key : ∀ O : Z.Opens, P O.toScheme (O.ι ≫ jZ) →
          HasFiniteTorDimension W.toRingedSpace
            ((DCAG.Cohomology.RelativeMayerVietoris.canonicalRightDerived
              (DCAG.Cohomology.RelativeMayerVietoris.restrictedPushforwardAlong
                (DCAG.SchemeCohomology.hom (jZ ≫ g)) (DCAG.SchemeCohomology.hom O.ι))).obj
              ((DerivedCategory.singleFunctor Z.Modules 0).obj B)) := by
        intro O hO
        have hflO : IsFlatOver ((O.ι ≫ jZ) ≫ g).toLRSHom.toShHom (B.restrict O.ι) := by
          rw [Category.assoc]
          exact isFlatOver_restrict_ι (jZ ≫ g) O B hflB
        obtain ⟨a, b, hab⟩ :=
          hO _ (Scheme.Modules.isQuasicoherent_restrictFunctor (f := O.ι) B) hflO
        rw [Category.assoc] at hab
        exact ⟨a, b, HasTorAmplitude.of_iso (X := W.toRingedSpace) hab
          ((restrictedDerivedPushforwardRestrictFunctorIso (jZ ≫ g) O.ι).app _ ≪≫
            (schemeDerivedPushforward (O.ι ≫ jZ ≫ g)).mapIso
              (((Scheme.Modules.restrictFunctor O.ι).mapDerivedCategorySingleFunctor 0).app B))⟩
      exact hasFiniteTorDimension_derivedPushforward_of_twoOpenCover (jZ ≫ g) U V hUV _
        (key U hPU) (key V hPV) (key (U ⊓ V) hPUV)
  have hfin := hP B inferInstance (by rwa [Category.id_comp])
  rwa [Category.id_comp] at hfin

end AlgebraicGeometry
