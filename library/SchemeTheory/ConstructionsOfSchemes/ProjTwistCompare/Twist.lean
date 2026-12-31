/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistCompare/Twist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.SectionValue

/-!
# The comparison maps on twists for the morphism induced by a graded ring homomorphism

For a homomorphism `ψ : 𝒜 →+*ᵍ ℬ` of nonnegatively graded rings with induced morphism `mapHom : U(ψ)
⟶ Proj 𝒜` and every `n : ℤ` there is a morphism of sheaves of modules

`θ n : mapHom* 𝒪_{Proj 𝒜}(n) ⟶ ι* 𝒪_{Proj ℬ}(n)`,

where `ι : U(ψ) ⟶ Proj ℬ` is the inclusion ([Stacks, Tag 01MY]).

## Main definitions

* `DCAG.AlgebraicGeometry.ProjTwistCompare.twistFibreMap`: The map `a / s ↦ ψ a / ψ s` from the
  fibre of the twists at the image of a point of `U(ψ)` to that at the point.
* `DCAG.AlgebraicGeometry.ProjTwistCompare.twistSection`: The comparison map on sections of the
  `n`-th twist: a family of homogeneous fractions `a / s` over an open `U` of `Proj 𝒜` goes to the
  family `ψ a / ψ s` over the image of `mapHom ⁻¹ᵁ U`.
* `DCAG.AlgebraicGeometry.ProjTwistCompare.twistPushforwardMap`: The transpose of `θ`: the morphism
  `𝒪_{Proj 𝒜}(n) ⟶ mapHom_* (𝒪_{Proj ℬ}(n)|_{U(ψ)})`.
* `DCAG.AlgebraicGeometry.ProjTwistCompare.twistMap`: The comparison map `mapHom* 𝒪_{Proj 𝒜}(n) ⟶ ι*
  𝒪_{Proj ℬ}(n)` on the `n`-th twist ([Stacks, Tag 01MY]).
* `DCAG.AlgebraicGeometry.ProjTwistCompare.ProjMapData` and
  `DCAG.AlgebraicGeometry.ProjTwistCompare.projMapData`: the morphism induced by `ψ` with its maps
  on all twists.

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistCompare.twistFibreMap_mk`: The fibre comparison sends `a / s` to
  `ψ a / ψ s`.
* `DCAG.AlgebraicGeometry.ProjTwistCompare.twistSection_val` and
  `DCAG.AlgebraicGeometry.ProjTwistCompare.twistPushforwardMap_app_val`: the formula `a / s ↦ ψ a /
  ψ s` at every point.
* `DCAG.AlgebraicGeometry.ProjTwistCompare.twistFibreMap_val_app`: The value of `mapHom.app U r` at
  a point is the image under `twistFibreMap` of the value of `r` at the image of the point.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousIdeal HomogeneousLocalization TopologicalSpace CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain

namespace DCAG.AlgebraicGeometry.ProjTwistCompare

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u w w'

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-! ### Reading a point of an image back into the domain of definition -/

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- A point of the image of an open of `U(ψ)` lies in `U(ψ)`. -/
theorem mem_mapDomain_of_mem_image (ψ : 𝒜 →+*ᵍ ℬ)
    {V : (mapDomain 𝒜 ℬ ψ).toScheme.Opens} {z : AlgebraicGeometry.Proj ℬ}
    (hz : z ∈ (mapDomain 𝒜 ℬ ψ).ι ''ᵁ V) : z ∈ mapDomain 𝒜 ℬ ψ := by
  obtain ⟨y, -, rfl⟩ := hz
  exact y.2

/-- A point of the image of an open `V ⊆ U(ψ)`, read back as a point of `U(ψ)`. -/
def liftPt (ψ : 𝒜 →+*ᵍ ℬ) {V : (mapDomain 𝒜 ℬ ψ).toScheme.Opens}
    (z : ↥((mapDomain 𝒜 ℬ ψ).ι ''ᵁ V)) : (mapDomain 𝒜 ℬ ψ).toScheme :=
  ⟨z.1, mem_mapDomain_of_mem_image 𝒜 ℬ ψ z.2⟩

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- `liftPt` lands in the open whose image was taken. -/
theorem liftPt_mem (ψ : 𝒜 →+*ᵍ ℬ) {V : (mapDomain 𝒜 ℬ ψ).toScheme.Opens}
    (z : ↥((mapDomain 𝒜 ℬ ψ).ι ''ᵁ V)) : liftPt 𝒜 ℬ ψ z ∈ V := by
  have hz := z.2
  obtain ⟨y, hy, hzy⟩ := hz
  have he : liftPt 𝒜 ℬ ψ z = y := Subtype.ext hzy.symm
  rw [he]
  exact hy

/-! ### The comparison on the fibres of the twisting sheaves -/

/-- The map `a / s ↦ ψ a / ψ s` from the fibre of the twists at the image of a point of `U(ψ)` to
that at the point. -/
def twistFibreMap (ψ : 𝒜 →+*ᵍ ℬ) (y : (mapDomain 𝒜 ℬ ψ).toScheme) :
    ModuleFiber (M := A) 𝒜 (basePoint 𝒜 ℬ ψ y) →+*
      ModuleFiber (M := B) ℬ (ambientPoint 𝒜 ℬ ψ y) :=
  fibreMap 𝒜 ℬ ψ _ _ (basePoint_asHomogeneousIdeal 𝒜 ℬ ψ y)

/-- The fibre comparison sends `a / s` to `ψ a / ψ s`. -/
theorem twistFibreMap_mk (ψ : 𝒜 →+*ᵍ ℬ) (y : (mapDomain 𝒜 ℬ ψ).toScheme) (a s : A)
    (hs : s ∉ (basePoint 𝒜 ℬ ψ y).asHomogeneousIdeal.toIdeal)
    (hψs : ψ s ∉ (ambientPoint 𝒜 ℬ ψ y).asHomogeneousIdeal.toIdeal) :
    twistFibreMap 𝒜 ℬ ψ y (LocalizedModule.mk a ⟨s, hs⟩) =
      LocalizedModule.mk (ψ a) ⟨ψ s, hψs⟩ :=
  fibreMap_mk 𝒜 ℬ ψ _ _ _ a s hs hψs

/-- The fibre comparison agrees with the one on the structure sheaves, after `val`. -/
theorem val_fibreHom (ψ : 𝒜 →+*ᵍ ℬ) (y : (mapDomain 𝒜 ℬ ψ).toScheme)
    (c : AtPrime 𝒜 (basePoint 𝒜 ℬ ψ y).asHomogeneousIdeal.toIdeal) :
    (fibreHom 𝒜 ℬ ψ y c).val = twistFibreMap 𝒜 ℬ ψ y c.val :=
  val_homogeneousFibreMap 𝒜 ℬ ψ _ _ _ c

/-! ### The comparison on sections -/

/-- The image family: the comparison on sections, before the local-fraction condition. -/
def twistFamily (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) (U : (AlgebraicGeometry.Proj 𝒜).Opens)
    (a : (twistingSheaf 𝒜 n).val.obj (.op U))
    (z : ↑((mapDomain 𝒜 ℬ ψ).ι ''ᵁ (mapHom 𝒜 ℬ ψ ⁻¹ᵁ U))) :
    ModuleFiber (M := B) ℬ (ambientPoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z)) :=
  twistFibreMap 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z)
    (a.1 ⟨basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z), liftPt_mem 𝒜 ℬ ψ z⟩)

/-- The comparison map on sections of the `n`-th twist: a family of homogeneous fractions `a / s`
over an open `U` of `Proj 𝒜` goes to the family `ψ a / ψ s` over the image of `mapHom ⁻¹ᵁ U`. -/
def twistSection (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) (U : (AlgebraicGeometry.Proj 𝒜).Opens)
    (a : (twistingSheaf 𝒜 n).val.obj (.op U)) :
    (twistingSheaf ℬ n).val.obj
      (.op ((mapDomain 𝒜 ℬ ψ).ι ''ᵁ (mapHom 𝒜 ℬ ψ ⁻¹ᵁ U))) := by
  refine ⟨twistFamily 𝒜 ℬ ψ n U a, ?_⟩
  intro z
  obtain ⟨V₀, hxV₀, i, k, m, s, hm, hs, hns, heq⟩ :=
    a.2 ⟨basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z), liftPt_mem 𝒜 ℬ ψ z⟩
  have hVU : mapHom 𝒜 ℬ ψ ⁻¹ᵁ V₀ ≤ mapHom 𝒜 ℬ ψ ⁻¹ᵁ U := fun p hp ↦ leOfHom i hp
  refine ⟨(mapDomain 𝒜 ℬ ψ).ι ''ᵁ (mapHom 𝒜 ℬ ψ ⁻¹ᵁ V₀),
    mem_image_of_mem 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z) hxV₀,
    homOfLE (Scheme.Hom.image_mono _ hVU), k, ψ m, ψ s,
    map_mem_twistGrading 𝒜 ℬ ψ n (k : ℤ) hm, ψ.map_mem hs, ?_, ?_⟩
  · exact fun q ↦ notMem_of_notMem 𝒜 ℬ ψ hs (liftPt 𝒜 ℬ ψ q)
      (hns ⟨basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ q), liftPt_mem 𝒜 ℬ ψ q⟩)
  · intro q
    refine Eq.trans ?_ (twistFibreMap_mk 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ q) m s
      (hns ⟨basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ q), liftPt_mem 𝒜 ℬ ψ q⟩) _)
    exact congrArg (twistFibreMap 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ q))
      (heq ⟨basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ q), liftPt_mem 𝒜 ℬ ψ q⟩)

/-- The defining pointwise formula for the comparison on sections. -/
theorem twistSection_val (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ)
    (U : (AlgebraicGeometry.Proj 𝒜).Opens) (a : (twistingSheaf 𝒜 n).val.obj (.op U))
    (z : ↑((mapDomain 𝒜 ℬ ψ).ι ''ᵁ (mapHom 𝒜 ℬ ψ ⁻¹ᵁ U))) :
    (twistSection 𝒜 ℬ ψ n U a).1 z =
      twistFibreMap 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z)
        (a.1 ⟨basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z), liftPt_mem 𝒜 ℬ ψ z⟩) := rfl

/-! ### Linearity -/

/-- The value of `mapHom.app U r` at a point is the image under `twistFibreMap` of the value of `r`
at the image of the point. -/
theorem twistFibreMap_val_app (ψ : 𝒜 →+*ᵍ ℬ)
    (U : (AlgebraicGeometry.Proj 𝒜).Opens) (r : Γ(AlgebraicGeometry.Proj 𝒜, U))
    (z : ↑((mapDomain 𝒜 ℬ ψ).ι ''ᵁ (mapHom 𝒜 ℬ ψ ⁻¹ᵁ U))) :
    twistFibreMap 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z)
        (HomogeneousLocalization.val
          (r.1 ⟨basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z), liftPt_mem 𝒜 ℬ ψ z⟩)) =
      HomogeneousLocalization.val ((((mapHom 𝒜 ℬ ψ).app U).hom' r).1 z) := by
  rw [← val_fibreHom]
  exact (congrArg HomogeneousLocalization.val
    (val_app 𝒜 ℬ ψ U r (liftPt 𝒜 ℬ ψ z) (liftPt_mem 𝒜 ℬ ψ z))).symm

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- On sections over the image of an open, the comparison isomorphism of the inclusion of an open
subscheme is the identity. -/
theorem ι_appIso_inv_apply (ψ : 𝒜 →+*ᵍ ℬ)
    (V : (mapDomain 𝒜 ℬ ψ).toScheme.Opens) (t : Γ((mapDomain 𝒜 ℬ ψ).toScheme, V)) :
    ((mapDomain 𝒜 ℬ ψ).ι.appIso V).inv.hom' t = t := by
  exact congr(($(Scheme.Opens.ι_appIso (mapDomain 𝒜 ℬ ψ) V)).inv.hom' t)

/-- `twistFibreMap_val_app` for the scalar action on the sections of the pushforward. -/
theorem val_app_val (ψ : 𝒜 →+*ᵍ ℬ) (U : (AlgebraicGeometry.Proj 𝒜).Opens)
    (r : Γ(AlgebraicGeometry.Proj 𝒜, U))
    (z : ↑((mapDomain 𝒜 ℬ ψ).ι ''ᵁ (mapHom 𝒜 ℬ ψ ⁻¹ᵁ U))) :
    twistFibreMap 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z)
        (HomogeneousLocalization.val
          (r.1 ⟨basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z), liftPt_mem 𝒜 ℬ ψ z⟩)) =
      HomogeneousLocalization.val
        ((((mapDomain 𝒜 ℬ ψ).ι.appIso (mapHom 𝒜 ℬ ψ ⁻¹ᵁ U)).inv.hom'
          (((mapHom 𝒜 ℬ ψ).app U).hom' r)).1 z) := by
  rw [ι_appIso_inv_apply]
  exact twistFibreMap_val_app 𝒜 ℬ ψ U r z

/-- The comparison on sections is additive, pointwise. -/
theorem twistSection_add_val (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ)
    (U : (AlgebraicGeometry.Proj 𝒜).Opens) (a b : (twistingSheaf 𝒜 n).val.obj (.op U))
    (z : ↑((mapDomain 𝒜 ℬ ψ).ι ''ᵁ (mapHom 𝒜 ℬ ψ ⁻¹ᵁ U))) :
    (twistSection 𝒜 ℬ ψ n U (a + b)).1 z =
      (twistSection 𝒜 ℬ ψ n U a).1 z + (twistSection 𝒜 ℬ ψ n U b).1 z := by
  rw [twistSection_val, twistSection_val, twistSection_val]
  exact map_add _ _ _

/-! ### The adjoint morphism and the comparison on twists -/

/-- The comparison on sections, as a morphism of the underlying presheaves of abelian groups. -/
def twistPresheafMap (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) :
    (twistingSheaf 𝒜 n).val.presheaf ⟶
      ((Scheme.Modules.pushforward (mapHom 𝒜 ℬ ψ)).obj
        ((Scheme.Modules.restrictFunctor (mapDomain 𝒜 ℬ ψ).ι).obj
          (twistingSheaf ℬ n))).val.presheaf where
  app U := AddCommGrpCat.ofHom
    { toFun := twistSection 𝒜 ℬ ψ n U.unop
      map_zero' := Subtype.ext (funext fun z ↦
        map_zero (twistFibreMap 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z)))
      map_add' := fun a b ↦ Subtype.ext (funext fun z ↦
        twistSection_add_val 𝒜 ℬ ψ n U.unop a b z) }
  naturality := by
    intro U V f
    ext a
    exact Subtype.ext (funext fun _ ↦ rfl)

/-- The transpose of `θ`: the morphism `𝒪_{Proj 𝒜}(n) ⟶ mapHom_* (𝒪_{Proj ℬ}(n)|_{U(ψ)})`. -/
def twistPushforwardMap (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) :
    twistingSheaf 𝒜 n ⟶ (Scheme.Modules.pushforward (mapHom 𝒜 ℬ ψ)).obj
      ((Scheme.Modules.restrictFunctor (mapDomain 𝒜 ℬ ψ).ι).obj (twistingSheaf ℬ n)) :=
  ⟨PresheafOfModules.homMk (twistPresheafMap 𝒜 ℬ ψ n) (fun U r m ↦ by
    refine Subtype.ext (funext fun z ↦ ?_)
    have hL : ((ConcreteCategory.hom ((twistPresheafMap 𝒜 ℬ ψ n).app U)) (r • m)).1 z =
        twistFibreMap 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z)
          ((r • m).1 ⟨basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z), liftPt_mem 𝒜 ℬ ψ z⟩) := rfl
    refine Eq.trans hL ?_
    refine Eq.trans (map_mul (twistFibreMap 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z))
      (HomogeneousLocalization.val
        (r.1 ⟨basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z), liftPt_mem 𝒜 ℬ ψ z⟩))
      (m.1 ⟨basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z), liftPt_mem 𝒜 ℬ ψ z⟩)) ?_
    exact congrArg (fun c ↦ c * twistFibreMap 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z)
        (m.1 ⟨basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z), liftPt_mem 𝒜 ℬ ψ z⟩))
      (val_app_val 𝒜 ℬ ψ U.unop r z))⟩

/-- The value at a point of the image of a section under the comparison map is the image under
`twistFibreMap` of its value. -/
theorem twistPushforwardMap_app_val (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ)
    (U : (Opens ↑(AlgebraicGeometry.Proj 𝒜))ᵒᵖ)
    (a : (twistingSheaf 𝒜 n).val.obj U)
    (z : ↑((mapDomain 𝒜 ℬ ψ).ι ''ᵁ (mapHom 𝒜 ℬ ψ ⁻¹ᵁ U.unop))) :
    (((twistPushforwardMap 𝒜 ℬ ψ n).val.app U).hom' a).1 z =
      twistFibreMap 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z)
        (a.1 ⟨basePoint 𝒜 ℬ ψ (liftPt 𝒜 ℬ ψ z), liftPt_mem 𝒜 ℬ ψ z⟩) := rfl

/-- The comparison map `mapHom* 𝒪_{Proj 𝒜}(n) ⟶ ι* 𝒪_{Proj ℬ}(n)` on the `n`-th twist
([Stacks, Tag 01MY]). -/
def twistMap (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) :
    (Scheme.Modules.pullback (mapHom 𝒜 ℬ ψ)).obj (twistingSheaf 𝒜 n) ⟶
      (Scheme.Modules.pullback (mapDomain 𝒜 ℬ ψ).ι).obj (twistingSheaf ℬ n) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (mapHom 𝒜 ℬ ψ)).homEquiv _ _).symm
      (twistPushforwardMap 𝒜 ℬ ψ n) ≫
    (Scheme.Modules.restrictFunctorIsoPullback (mapDomain 𝒜 ℬ ψ).ι).hom.app
      (twistingSheaf ℬ n)

/-! ### The bundle -/

/-- The morphism induced by a graded ring homomorphism on its domain of definition, with its
comparison maps on all twists ([Stacks, Tag 01MY]). -/
structure ProjMapData (ψ : 𝒜 →+*ᵍ ℬ) where
  /-- The morphism of schemes `U(ψ) ⟶ Proj 𝒜`. -/
  hom : (mapDomain 𝒜 ℬ ψ).toScheme ⟶ AlgebraicGeometry.Proj 𝒜
  /-- The comparison map on the `n`-th twist. -/
  twistMap : ∀ n : ℤ,
    (Scheme.Modules.pullback hom).obj (twistingSheaf 𝒜 n) ⟶
      (Scheme.Modules.pullback (mapDomain 𝒜 ℬ ψ).ι).obj (twistingSheaf ℬ n)

/-- The canonical bundle of Tag 01MY: the glued morphism `mapHom` together with the comparison maps
`θ` on all twists. -/
@[stacks 01MY "the morphism and the maps on all twists"]
def projMapData (ψ : 𝒜 →+*ᵍ ℬ) : ProjMapData 𝒜 ℬ ψ where
  hom := mapHom 𝒜 ℬ ψ
  twistMap := twistMap 𝒜 ℬ ψ

/-- The underlying morphism of the canonical bundle is `mapHom`. -/
theorem projMapData_hom (ψ : 𝒜 →+*ᵍ ℬ) :
    (projMapData 𝒜 ℬ ψ).hom = mapHom 𝒜 ℬ ψ := rfl

/-- The twist maps of the canonical bundle are `twistMap`. -/
theorem projMapData_twistMap (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) :
    (projMapData 𝒜 ℬ ψ).twistMap n = twistMap 𝒜 ℬ ψ n := rfl

end DCAG.AlgebraicGeometry.ProjTwistCompare
