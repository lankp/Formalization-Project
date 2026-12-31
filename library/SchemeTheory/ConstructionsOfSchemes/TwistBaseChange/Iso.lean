/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistBaseChange/Iso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistBaseChange.Sections
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The comparison maps of the twists under localization at an element of degree zero

Let `ψ : 𝒜 →+*ᵍ ℬ` exhibit `B` as the localization of `A` at an element of degree zero. Then the
comparison map from the pullback of `𝒪(n)` on `Proj 𝒜` to the restriction of `𝒪(n)` on `Proj ℬ` to
`U(ψ)` is an isomorphism for every `n` [Stacks, Tag 01NO]. The criterion proved here asks that `U(ψ)
⟶ Proj 𝒜` be an open immersion, that the maps on fibres be injective and that homogeneous fractions
lift.

## Main definitions

* `adjointTwistMap`: the morphism from `𝒪(n)` on `Proj 𝒜` to the pushforward of `𝒪(n)` on `U(ψ)`.
* `restrictTwistMap`: the comparison map from the restriction of `𝒪(n)` along the open immersion
  `U(ψ) ⟶ Proj 𝒜` to `𝒪(n)` on `U(ψ)`.

## Main results

* `isIso_twistMap_of_injective_of_fractionLift`: let `U(ψ) ⟶ Proj 𝒜` be an open immersion, let the
  maps on fibres be injective and let homogeneous fractions lift along `ψ`. Then the comparison map
  from the pullback of `𝒪(n)` is an isomorphism for every `n`.
* `mono_restrictTwistMap`: if the maps on fibres are injective, the comparison map is a
  monomorphism.
* `epi_restrictTwistMap`: if homogeneous fractions lift along `ψ`, the comparison map is an
  epimorphism.
* `isIso_restrictTwistMap`: if the maps on fibres are injective and homogeneous fractions lift along
  `ψ`, the comparison map is an isomorphism.
* `leftAdjointUniq_hom_app_homEquiv_symm`: the isomorphism between two left adjoints of one functor
  carries the transpose of a morphism for one adjunction to its transpose for the other.

## References

* [Stacks Project, Tag 01N3](https://stacks.math.columbia.edu/tag/01N3)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousIdeal HomogeneousLocalization TopologicalSpace CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare DCAG.AlgebraicGeometry.ProjTwistEpi
open DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.TwistBaseChange

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u w w'

/-! ### Two left adjoints of one right adjoint -/

/-- The isomorphism between two left adjoints of one functor carries the transpose of a morphism for
one adjunction to its transpose for the other. -/
theorem leftAdjointUniq_hom_app_homEquiv_symm {C D : Type*} [Category C] [Category D]
    {L L' : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (adj' : L' ⊣ R) {X : C} {Y : D}
    (φ : X ⟶ R.obj Y) :
    (Adjunction.leftAdjointUniq adj adj').hom.app X ≫ (adj'.homEquiv X Y).symm φ =
      (adj.homEquiv X Y).symm φ := by
  have h1 : adj.homEquiv X Y ((Adjunction.leftAdjointUniq adj adj').hom.app X ≫
      (adj'.homEquiv X Y).symm φ) = φ := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      Adjunction.unit_leftAdjointUniq_hom_app, ← Adjunction.homEquiv_unit,
      Equiv.apply_symm_apply]
  exact (adj.homEquiv X Y).injective (h1.trans (Equiv.apply_symm_apply _ _).symm)

/-- If the transpose of `φ` for one adjunction is an isomorphism, so is its transpose for any other
adjunction with the same right adjoint. -/
private theorem isIso_homEquiv_symm_of_isIso {C D : Type*} [Category C] [Category D]
    {L L' : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (adj' : L' ⊣ R) {X : C} {Y : D}
    (φ : X ⟶ R.obj Y) (h : IsIso ((adj.homEquiv X Y).symm φ)) :
    IsIso ((adj'.homEquiv X Y).symm φ) := by
  have : IsIso ((Adjunction.leftAdjointUniq adj adj').hom.app X ≫ (adj'.homEquiv X Y).symm φ) :=
    (leftAdjointUniq_hom_app_homEquiv_symm adj adj' φ).symm ▸ h
  exact IsIso.of_isIso_comp_left ((Adjunction.leftAdjointUniq adj adj').hom.app X) _

/-- For open immersions `f : X ⟶ Y` and `j : X ⟶ Z`, the morphism `M|_X ⟶ N|_X` which corresponds to
a morphism `M ⟶ f_* (N|_X)`. -/
def restrictTranspose {X Y Z : Scheme.{u}} (f : X ⟶ Y) (j : X ⟶ Z) [IsOpenImmersion f]
    [IsOpenImmersion j] {M : Y.Modules} {N : Z.Modules}
    (φ : M ⟶ (Scheme.Modules.pushforward f).obj ((Scheme.Modules.restrictFunctor j).obj N)) :
    (Scheme.Modules.restrictFunctor f).obj M ⟶ (Scheme.Modules.restrictFunctor j).obj N :=
  ((Scheme.Modules.restrictAdjunction f).homEquiv _ _).symm φ

/-- Over an open `V` of `X`, the morphism `M|_X ⟶ N|_X` which corresponds to `φ : M ⟶ f_* (N|_X)` is
`φ` over the image of `V`. -/
theorem restrictTranspose_app {X Y Z : Scheme.{u}} (f : X ⟶ Y) (j : X ⟶ Z) [IsOpenImmersion f]
    [IsOpenImmersion j] {M : Y.Modules} {N : Z.Modules}
    (φ : M ⟶ (Scheme.Modules.pushforward f).obj ((Scheme.Modules.restrictFunctor j).obj N))
    (V : X.Opens) :
    (restrictTranspose f j φ).app V = φ.app (f ''ᵁ V) ≫
      ((Scheme.Modules.restrictFunctor j).obj N).presheaf.map
        (eqToHom (f.preimage_image_eq V).symm).op := by
  rw [restrictTranspose, Adjunction.homEquiv_counit, Scheme.Modules.Hom.comp_app]
  exact congrArg (_ ≫ ·) (Scheme.Modules.restrictAdjunction_counit_app_app _ _ _)

/-- If the morphism `M|_X ⟶ N|_X` which corresponds to `φ : M ⟶ f_* (N|_X)` is an isomorphism, so is
the morphism `f^* M ⟶ N|_X` which corresponds to `φ`. -/
theorem isIso_homEquiv_symm_of_isIso_restrictTranspose {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (j : X ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion j] {M : Y.Modules} {N : Z.Modules}
    (φ : M ⟶ (Scheme.Modules.pushforward f).obj ((Scheme.Modules.restrictFunctor j).obj N))
    (h : IsIso (restrictTranspose f j φ)) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M
      ((Scheme.Modules.restrictFunctor j).obj N)).symm φ) :=
  isIso_homEquiv_symm_of_isIso (Scheme.Modules.restrictAdjunction f) _ φ h

section

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]
  (ψ : 𝒜 →+*ᵍ ℬ) [IsOpenImmersion (mapHom 𝒜 ℬ ψ)]

/-- The morphism from `𝒪(n)` on `Proj 𝒜` to the pushforward of `𝒪(n)` on `U(ψ)`. -/
@[ega "II 8.12.4" "special case"]
abbrev adjointTwistMap (n : ℤ) :
    Scheme.Modules.Hom (X := AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 n)
      ((Scheme.Modules.pushforward (mapHom 𝒜 ℬ ψ)).obj
        ((Scheme.Modules.restrictFunctor (mapDomain 𝒜 ℬ ψ).ι).obj (twistingSheaf ℬ n))) :=
  twistPushforwardMap 𝒜 ℬ ψ n

/-- The comparison map from the restriction of `𝒪(n)` along the open immersion `U(ψ) ⟶ Proj 𝒜` to
`𝒪(n)` on `U(ψ)`. -/
def restrictTwistMap (n : ℤ) :
    (Scheme.Modules.restrictFunctor (mapHom 𝒜 ℬ ψ)).obj (twistingSheaf 𝒜 n) ⟶
      (Scheme.Modules.restrictFunctor (mapDomain 𝒜 ℬ ψ).ι).obj (twistingSheaf ℬ n) :=
  restrictTranspose (mapHom 𝒜 ℬ ψ) (mapDomain 𝒜 ℬ ψ).ι (adjointTwistMap 𝒜 ℬ ψ n)

/-- Over an open `V` of `U(ψ)`, the comparison map is the comparison on sections over the image of
`V`. -/
theorem restrictTwistMap_app (n : ℤ) (V : (mapDomain 𝒜 ℬ ψ).toScheme.Opens) :
    (restrictTwistMap 𝒜 ℬ ψ n).app V =
      (adjointTwistMap 𝒜 ℬ ψ n).app (mapHom 𝒜 ℬ ψ ''ᵁ V) ≫
        ((Scheme.Modules.restrictFunctor (mapDomain 𝒜 ℬ ψ).ι).obj
          (twistingSheaf ℬ n)).presheaf.map
            (eqToHom ((mapHom 𝒜 ℬ ψ).preimage_image_eq V).symm).op :=
  restrictTranspose_app (mapHom 𝒜 ℬ ψ) (mapDomain 𝒜 ℬ ψ).ι (adjointTwistMap 𝒜 ℬ ψ n) V

/-- The value of the comparison map at a point is the map on fibres applied to the value of the
section. -/
theorem restrictTwistMap_app_val (n : ℤ) (V : (mapDomain 𝒜 ℬ ψ).toScheme.Opens)
    (s : (twistingSheaf 𝒜 n).val.obj (.op (mapHom 𝒜 ℬ ψ ''ᵁ V)))
    (w : ↑((mapDomain 𝒜 ℬ ψ).ι ''ᵁ V)) :
    (((restrictTwistMap 𝒜 ℬ ψ n).app V) s).1 w =
      twistFibreMap 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ w)
        (s.1 ⟨basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ w),
          ⟨liftPt 𝒜 ℬ ψ w, liftPt_mem 𝒜 ℬ ψ w, rfl⟩⟩) :=
  congrArg (fun ρ ↦ (ρ s).1 w) (restrictTwistMap_app 𝒜 ℬ ψ n V)

/-- Every point of the image of an open `V` of `U(ψ)` comes from a point of `V`. -/
theorem surjective_imageIndex (V : (mapDomain 𝒜 ℬ ψ).toScheme.Opens) :
    Function.Surjective (fun w : ↑((mapDomain 𝒜 ℬ ψ).ι ''ᵁ V) ↦
      (⟨basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ w),
        ⟨liftPt 𝒜 ℬ ψ w, liftPt_mem 𝒜 ℬ ψ w, rfl⟩⟩ : ↥(mapHom 𝒜 ℬ ψ ''ᵁ V))) := by
  rintro ⟨x, hx⟩
  obtain ⟨y, hyV, hyx⟩ := hx
  refine ⟨⟨(y.1 : AlgebraicGeometry.Proj ℬ), mem_image_of_mem 𝒜 ℬ ψ y hyV⟩, Subtype.ext ?_⟩
  have hlift : liftPt 𝒜 ℬ ψ
      (⟨(y.1 : AlgebraicGeometry.Proj ℬ), mem_image_of_mem 𝒜 ℬ ψ y hyV⟩ :
        ↑((mapDomain 𝒜 ℬ ψ).ι ''ᵁ V)) = y := Subtype.ext rfl
  change basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ _) = x
  rwa [hlift]

end

section Gate

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]
  (ψ : 𝒜 →+*ᵍ ℬ) [IsOpenImmersion (mapHom 𝒜 ℬ ψ)]

/-! ### Injectivity, hence monomorphy -/

/-- If the maps on fibres are injective, the comparison map is injective on sections over every open
of `U(ψ)`. -/
theorem injective_restrictTwistMap_app
    (hfib : ∀ y : (mapDomain 𝒜 ℬ ψ).toScheme, Function.Injective (twistFibreMap 𝒜 ℬ ψ y))
    (n : ℤ) (V : (mapDomain 𝒜 ℬ ψ).toScheme.Opens) :
    Function.Injective fun s ↦ (restrictTwistMap 𝒜 ℬ ψ n).app V s := by
  intro x y hxy
  refine Subtype.ext (funext ?_)
  refine (surjective_imageIndex 𝒜 ℬ ψ V).forall.mpr fun w ↦ ?_
  refine hfib (liftPt 𝒜 ℬ ψ w) ?_
  refine Eq.trans (restrictTwistMap_app_val 𝒜 ℬ ψ n V x w).symm ?_
  exact Eq.trans (congrFun (congrArg Subtype.val hxy) w)
    (restrictTwistMap_app_val 𝒜 ℬ ψ n V y w)

/-- If the maps on fibres are injective, the comparison map is a monomorphism. -/
theorem mono_restrictTwistMap
    (hfib : ∀ y : (mapDomain 𝒜 ℬ ψ).toScheme, Function.Injective (twistFibreMap 𝒜 ℬ ψ y))
    (n : ℤ) : Mono (restrictTwistMap 𝒜 ℬ ψ n) := by
  have happ : ∀ U, Mono (((Scheme.Modules.toPresheaf (mapDomain 𝒜 ℬ ψ).toScheme).map
      (restrictTwistMap 𝒜 ℬ ψ n)).app U) := fun U ↦
    ConcreteCategory.mono_of_injective _ (injective_restrictTwistMap_app 𝒜 ℬ ψ hfib n U.unop)
  exact (Scheme.Modules.toPresheaf _).mono_of_mono_map (NatTrans.mono_of_mono_app _)

/-! ### Local surjectivity, hence epimorphy -/

/-- If homogeneous fractions lift along `ψ`, the comparison map is an epimorphism. -/
theorem epi_restrictTwistMap (hlift : FractionLift 𝒜 ℬ ψ) (n : ℤ) :
    Epi (restrictTwistMap 𝒜 ℬ ψ n) := by
  have hind : Topology.IsInducing (mapHom 𝒜 ℬ ψ).base :=
    (mapHom 𝒜 ℬ ψ).isOpenEmbedding.isInducing
  refine DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective
    (restrictTwistMap 𝒜 ℬ ψ n) ?_
  refine (TopCat.Presheaf.isLocallySurjective_iff _).mpr ?_
  intro V t y hy
  obtain ⟨U, hU⟩ := exists_preimage_opens_of_isInducing (mapHom 𝒜 ℬ ψ) hind V
  subst hU
  obtain ⟨V₁, hV₁U, hyV₁, s, hs⟩ := exists_fractionSection_eq 𝒜 ℬ ψ hlift hind n U
    (show (twistingSheaf ℬ n).val.obj
      (.op ((mapDomain 𝒜 ℬ ψ).ι ''ᵁ (mapHom 𝒜 ℬ ψ ⁻¹ᵁ U))) from t) y hy
  have himg : mapHom 𝒜 ℬ ψ ''ᵁ (mapHom 𝒜 ℬ ψ ⁻¹ᵁ V₁) ≤ V₁ :=
    (mapHom 𝒜 ℬ ψ).image_preimage_le V₁
  refine ⟨mapHom 𝒜 ℬ ψ ⁻¹ᵁ V₁, fun p hp ↦ hV₁U hp,
    ⟨(twistingSheaf 𝒜 n).val.presheaf.map (homOfLE himg).op s, ?_⟩, hyV₁⟩
  refine Subtype.ext (funext fun w ↦ ?_)
  exact Eq.trans (restrictTwistMap_app_val 𝒜 ℬ ψ n (mapHom 𝒜 ℬ ψ ⁻¹ᵁ V₁) _ w) (hs w _)

/-! ### The isomorphism -/

/-- If the maps on fibres are injective and homogeneous fractions lift along `ψ`, the comparison map
is an isomorphism. -/
theorem isIso_restrictTwistMap
    (hfib : ∀ y : (mapDomain 𝒜 ℬ ψ).toScheme, Function.Injective (twistFibreMap 𝒜 ℬ ψ y))
    (hlift : FractionLift 𝒜 ℬ ψ) (n : ℤ) :
    IsIso (restrictTwistMap 𝒜 ℬ ψ n) :=
  have := mono_restrictTwistMap 𝒜 ℬ ψ hfib n
  have := epi_restrictTwistMap 𝒜 ℬ ψ hlift n
  isIso_of_mono_of_epi _

/-- Let `U(ψ) ⟶ Proj 𝒜` be an open immersion, let the maps on fibres be injective and let
homogeneous fractions lift along `ψ`. Then the comparison map from the pullback of `𝒪(n)` is an
isomorphism for every `n`. -/
theorem isIso_twistMap_of_injective_of_fractionLift
    (hfib : ∀ y : (mapDomain 𝒜 ℬ ψ).toScheme, Function.Injective (twistFibreMap 𝒜 ℬ ψ y))
    (hlift : FractionLift 𝒜 ℬ ψ) (n : ℤ) :
    IsIso (twistMap 𝒜 ℬ ψ n) := by
  have := isIso_restrictTwistMap 𝒜 ℬ ψ hfib hlift n
  have h4 := isIso_homEquiv_symm_of_isIso_restrictTranspose (mapHom 𝒜 ℬ ψ) (mapDomain 𝒜 ℬ ψ).ι
    (adjointTwistMap 𝒜 ℬ ψ n) this
  have h5 : IsIso ((Scheme.Modules.restrictFunctorIsoPullback (mapDomain 𝒜 ℬ ψ).ι).hom.app
      (twistingSheaf ℬ n)) := NatIso.isIso_app_of_isIso _ _
  rw [twistMap]
  infer_instance

end Gate

end DCAG.AlgebraicGeometry.TwistBaseChange

end
