/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EffectiveCartierDivisorSumEffective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCommutativity
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.CanonicalSectionRegular
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSum
public import Mathlib.Algebra.Category.Grp.Adjunctions
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence

/-!
# The sum of two effective Cartier divisors is an effective Cartier divisor

Let `D₁`, `D₂` be closed subspaces of an algebraic space `X`. If `D₂` is an effective Cartier
divisor, multiplication is an isomorphism `𝓘_{D₁} ⊗_{𝒪_X} 𝓘_{D₂} ≅ 𝓘_{D₁+D₂}`. So the sum of two
effective Cartier divisors is an effective Cartier divisor.

## Main definitions

* `DCAG.PresheafOfModules.Submodule.factor` factors a morphism of presheaves of modules through a
  submodule that contains its values.
* `DCAG.SheafOfModules.monoRange` is the image of a monomorphism of sheaves of modules.
* `AlgebraicGeometry.Space.sumIdealIso` is the isomorphism `𝓘_{D₁} ⊗_{𝒪_X} 𝓘_{D₂} ≅ 𝓘_{D₁+D₂}`.

## Main results

* `AlgebraicGeometry.Space.sieve_mem_of_forall_isAffine_hom`: a sieve that contains every affine
  chart over a fixed surjective chart is covering.
* `AlgebraicGeometry.Space.isEffectiveCartierDivisor_sumClosedSubspaces`: the sum of two effective
  Cartier divisors is an effective Cartier divisor.

## Implementation notes

The category of `𝒪_X`-modules is written in two ways that agree by definition but not in syntax,
through `structureRingSheaf` and through the `structureSheaf` of the sheafification of tensor
products. So monomorphisms are passed as explicit arguments.

## References

* [Stacks Project, Tag 083V](https://stacks.math.columbia.edu/tag/083V)
* [Stacks Project, Tag 083U](https://stacks.math.columbia.edu/tag/083U)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite
open DCAG (ringPresheaf)
open DCAG.SheafOfModules.Invertible

namespace DCAG.PresheafOfModules.Submodule

universe u v w

/-- A morphism of presheaves of modules whose values lie in a submodule, as a morphism to that
submodule. -/
noncomputable def factor {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}}
    {P M : _root_.PresheafOfModules.{w} R} (N : M.Submodule) (f : P ⟶ M)
    (hf : ∀ (U : Cᵒᵖ) (x : P.obj U), f.app U x ∈ N.obj U) :
    P ⟶ N.toPresheafOfModules where
  app U := ModuleCat.ofHom (LinearMap.codRestrict (N.obj U) (f.app U).hom (hf U))
  naturality {U V} g := by
    ext x
    exact Subtype.ext (_root_.PresheafOfModules.naturality_apply f g x)

end DCAG.PresheafOfModules.Submodule

namespace DCAG.SheafOfModules

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  {F G : _root_.SheafOfModules.{w} R} (f : F ⟶ G) (hf : Mono f)

/-- The image of a monomorphism of sheaves of modules, a sheaf of submodules of the target. -/
noncomputable def monoRange : G.Submodule where
  obj U := LinearMap.range (f.val.app U).hom
  map {U V} g := by
    rintro _ ⟨x, rfl⟩
    exact ⟨F.val.map g x, _root_.PresheafOfModules.naturality_apply f.val g x⟩
  isSheaf := by
    have := hf
    let ft := Functor.whiskerRight ((_root_.SheafOfModules.toSheaf R).map f).hom
      (forget AddCommGrpCat)
    have hmv : Mono f.val := (_root_.SheafOfModules.forget R).map_mono f
    have hmono : Mono ft := by
      have : ∀ U, Mono (ft.app U) := fun U ↦
        (CategoryTheory.mono_iff_injective (ft.app U)).mpr
          (_root_.PresheafOfModules.injective_of_mono f.val U)
      exact NatTrans.mono_of_mono_app ft
    have hsh (M : _root_.SheafOfModules.{w} R) :
        Presieve.IsSheaf J (M.val.presheaf ⋙ forget AddCommGrpCat) := by
      rw [← isSheaf_iff_isSheaf_of_type]
      exact GrothendieckTopology.HasSheafCompose.isSheaf _ M.isSheaf
    exact ((Subfunctor.range ft).isSheaf_iff (hsh G)).mp
      (Presieve.isSheaf_iso J (asIso (Subfunctor.toRange ft)) (hsh F))

/-- A monomorphism of sheaves of modules is an isomorphism onto its image. -/
noncomputable def monoRangeIso : F ≅ (monoRange f hf).toSheafOfModules := by
  have := hf
  have : Mono f.val := (_root_.SheafOfModules.forget R).map_mono f
  refine (_root_.SheafOfModules.fullyFaithfulForget R).preimageIso ?_
  refine _root_.PresheafOfModules.isoMk (fun U ↦
    (LinearEquiv.ofInjective (f.val.app U).hom
      (_root_.PresheafOfModules.injective_of_mono f.val U)).toModuleIso) ?_
  intro U V g
  ext x
  exact Subtype.ext (_root_.PresheafOfModules.naturality_apply f.val g x)

/-- The isomorphism onto the image, followed by the inclusion of the image, is the monomorphism. -/
theorem monoRangeIso_hom_ι : (monoRangeIso f hf).hom ≫ (monoRange f hf).ι = f := by
  ext U x
  rfl

/-- The image of a monomorphism is contained in every sheaf of submodules through which it
factors. -/
theorem monoRange_le (N : G.Submodule) (l : F ⟶ N.toSheafOfModules) (hl : l ≫ N.ι = f) :
    monoRange f hf ≤ N := by
  intro U y hy
  obtain ⟨x, rfl⟩ := hy
  have h := congrArg (fun g : F ⟶ G ↦ g.val.app U x) hl
  rw [← h]
  exact (l.val.app U x).property

/-- The isomorphism between equal sheaves of submodules is compatible with their inclusions. -/
theorem submodule_eqToIso_hom_ι {M : _root_.SheafOfModules.{w} R} {I N : M.Submodule}
    (h : I = N) :
    (eqToIso (congrArg _root_.SheafOfModules.Submodule.toSheafOfModules h)).hom ≫ N.ι = I.ι := by
  subst h
  simp

section Sheafify

open DCAG.SheafOfModules.TensorSheafification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The unit of sheafification followed by the morphism adjoint to `φ` is `φ`. -/
private theorem unit_comp_homEquiv_symm_val
    {P : _root_.PresheafOfModules.{w} (structureSheaf O hO).obj}
    {N : _root_.SheafOfModules.{w} (structureSheaf O hO)} (φ : P ⟶ N.val) :
    (structureSheafificationAdjunction O hO).unit.app P ≫
      (((structureSheafificationAdjunction O hO).homEquiv P N).symm φ).val = φ :=
  ((structureSheafificationAdjunction O hO).homEquiv_unit _ _ _).symm.trans
    (Equiv.apply_symm_apply _ _)

end Sheafify

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-! ### Affine charts over the chart on which the sum is formed -/

/-- The chart on which `AlgebraicGeometry.Space.sumClosedSubspaces` is formed, as an object of the
small étale site. -/
abbrev sumAtlasChart : SmallEtale B S hS X.1 :=
  ⟨CostructuredArrow.mk (atlasHom B S hS X), atlasHom_etale B S hS X⟩

/-- The chart `sumAtlasChart` is surjective. -/
theorem sumAtlasChart_isSurjective : IsSurjective B S hS (sumAtlasChart B S hS X).1.hom :=
  (presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 _
    (atlasHom B S hS X)).1 (atlasHom_surjective B S hS X)

/-- A sieve on an étale chart `U` is covering if it contains every morphism to `U` from an affine
chart that maps to a fixed surjective chart. -/
theorem sieve_mem_of_forall_isAffine_hom (Uc : SmallEtale B S hS X.1)
    (hsurj : IsSurjective B S hS Uc.1.hom) (U : SmallEtale B S hS X.1)
    (T : Sieve U)
    (h : ∀ A : SmallEtale B S hS X.1,
      IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj A)) →
      (A ⟶ Uc) → ∀ k : A ⟶ U, T k) :
    T ∈ SmallEtale.topology B S hS X.1 U := by
  have : (AffineEtale.inclusion B S hS X.1).IsCoverDense
      (SmallEtale.topology B S hS X.1) :=
    (AffineEtale.inclusion_isSpecialCocontinuous B S hS X.1 X.2).2.isCoverDense'
  refine (SmallEtale.topology B S hS X.1).transitive
    (SmallEtale.coversTop_of_isSurjective B S hS X.1 X.2 Uc hsurj U) _ ?_
  rintro Y f ⟨i, ⟨m⟩⟩
  refine (SmallEtale.topology B S hS X.1).superset_covering ?_
    ((AffineEtale.inclusion B S hS X.1).is_cover_of_isCoverDense
      (SmallEtale.topology B S hS X.1) Y)
  rintro Z g ⟨A, l, k, ⟨rfl⟩⟩
  change T ((l ≫ k) ≫ f)
  simpa only [Category.assoc] using T.downward_closed (h _ A.property (k ≫ m) (k ≫ f)) l

/-- A function lies in a sheaf of ideals of `𝒪_X` if its restrictions to the affine charts that map
to a fixed surjective chart do. -/
theorem mem_structureSubmodule_of_forall_isAffine_hom (Uc : SmallEtale B S hS X.1)
    (hsurj : IsSurjective B S hS Uc.1.hom)
    (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (U : (SmallEtale B S hS X.1)ᵒᵖ)
    (s : ToType ((structureRingSheaf B S hS X).obj.obj U))
    (h : ∀ A : SmallEtale B S hS X.1,
      IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj A)) →
      (A ⟶ Uc) → ∀ k : A ⟶ U.unop,
        ((structureRingSheaf B S hS X).obj.map k.op).hom s ∈ N.obj (op A)) :
    s ∈ N.obj U :=
  N.isSheaf s (sieve_mem_of_forall_isAffine_hom B S hS X Uc hsurj U.unop _ h)

/-! ### The multiplication of two defining ideal sheaves, at the level of presheaves -/

section Multiplication

/-- A section of the presheaf of modules underlying `𝒪_X`, as a function. -/
def unitSectionOf {U : (SmallEtale B S hS X.1)ᵒᵖ}
    (z : (modulePresheaf B S hS X (SheafOfModules.unit (structureRingSheaf B S hS X))).obj U) :
    ToType ((structureRingSheaf B S hS X).obj.obj U) := z

/-- The map `unitSectionOf` takes zero to zero. -/
@[simp]
theorem unitSectionOf_zero {U : (SmallEtale B S hS X.1)ᵒᵖ} :
    unitSectionOf B S hS X
      (0 : (modulePresheaf B S hS X
        (SheafOfModules.unit (structureRingSheaf B S hS X))).obj U) = 0 :=
  rfl

/-- The map `unitSectionOf` is additive. -/
@[simp]
theorem unitSectionOf_add {U : (SmallEtale B S hS X.1)ᵒᵖ}
    (z z' : (modulePresheaf B S hS X
      (SheafOfModules.unit (structureRingSheaf B S hS X))).obj U) :
    unitSectionOf B S hS X (z + z') =
      unitSectionOf B S hS X z + unitSectionOf B S hS X z' :=
  rfl

variable (D₁ D₂ : ClosedSubspaces B S hS X.1)

/-- The multiplication `𝓘_{D₁} ⊗_{𝒪_X} 𝓘_{D₂} ⟶ 𝒪_X` of the defining ideal sheaves of two closed
subspaces, as a morphism of presheaves of modules. -/
def idealMulPresheafHom :
    modulePresheaf B S hS X (idealSheafOfModules B S hS X D₁) ⊗
        modulePresheaf B S hS X (idealSheafOfModules B S hS X D₂) ⟶
      modulePresheaf B S hS X (SheafOfModules.unit (structureRingSheaf B S hS X)) :=
  (valPresheafMap (structureCommRings B S hS X) (structureRingSheaf B S hS X).property
        (definingIdealSheaf B S hS X D₁).ι ⊗ₘ
      𝟙 (modulePresheaf B S hS X (idealSheafOfModules B S hS X D₂))) ≫
    (λ_ (modulePresheaf B S hS X (idealSheafOfModules B S hS X D₂))).hom ≫
      valPresheafMap (structureCommRings B S hS X) (structureRingSheaf B S hS X).property
        (definingIdealSheaf B S hS X D₂).ι

/-- The product of the defining ideals of `D₁` and `D₂` is contained in the defining ideal of
`D₁ + D₂`. -/
theorem mul_mem_definingIdealAt_sumClosedSubspaces (U : (SmallEtale B S hS X.1)ᵒᵖ)
    {a b : ToType ((structureRingSheaf B S hS X).obj.obj U)}
    (ha : a ∈ definingIdealAt B S hS X D₁ U) (hb : b ∈ definingIdealAt B S hS X D₂ U) :
    a * b ∈ definingIdealAt B S hS X (sumClosedSubspaces B S hS X D₁ D₂) U := by
  refine mem_structureSubmodule_of_forall_isAffine_hom B S hS X (sumAtlasChart B S hS X)
    (sumAtlasChart_isSurjective B S hS X)
    (definingIdealSheaf B S hS X (sumClosedSubspaces B S hS X D₁ D₂)) U _
    fun A hA m k ↦ ?_
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj A.1.left) := hA
  rw [definingIdealSheaf_obj, definingIdealAt_sumClosedSubspaces_of_isAffine B S hS X D₁ D₂ A m,
    map_mul]
  exact Ideal.mul_mem_mul (definingIdealAt_map B S hS X D₁ k.op a ha)
    (definingIdealAt_map B S hS X D₂ k.op b hb)

/-- The values of `idealMulPresheafHom` lie in the defining ideal of the sum. -/
theorem idealMulPresheafHom_mem (U : (SmallEtale B S hS X.1)ᵒᵖ)
    (z : (modulePresheaf B S hS X (idealSheafOfModules B S hS X D₁) ⊗
      modulePresheaf B S hS X (idealSheafOfModules B S hS X D₂)).obj U) :
    unitSectionOf B S hS X (((idealMulPresheafHom B S hS X D₁ D₂).app U).hom z) ∈
      definingIdealAt B S hS X (sumClosedSubspaces B S hS X D₁ D₂) U := by
  refine TensorProduct.inductionOn (motive := fun z ↦ unitSectionOf B S hS X
      (((idealMulPresheafHom B S hS X D₁ D₂).app U).hom z) ∈
      definingIdealAt B S hS X (sumClosedSubspaces B S hS X D₁ D₂) U) z
    (fun x y ↦ ?_) (fun w w' hw hw' ↦ ?_)
  · exact mul_mem_definingIdealAt_sumClosedSubspaces B S hS X D₁ D₂ U x.2 y.2
  · exact cast (congrArg
      (fun v ↦ unitSectionOf B S hS X v ∈
        definingIdealAt B S hS X (sumClosedSubspaces B S hS X D₁ D₂) U)
      (map_add ((idealMulPresheafHom B S hS X D₁ D₂).app U).hom w w').symm)
      (Submodule.add_mem _ hw hw')

/-- The multiplication `𝓘_{D₁} ⊗_{𝒪_X} 𝓘_{D₂} ⟶ 𝓘_{D₁+D₂}`, as a morphism of presheaves of
modules. -/
def idealMulToSumPresheaf :
    modulePresheaf B S hS X (idealSheafOfModules B S hS X D₁) ⊗
        modulePresheaf B S hS X (idealSheafOfModules B S hS X D₂) ⟶
      modulePresheaf B S hS X
        (idealSheafOfModules B S hS X (sumClosedSubspaces B S hS X D₁ D₂)) :=
  DCAG.PresheafOfModules.Submodule.factor
    (definingIdealSheaf B S hS X (sumClosedSubspaces B S hS X D₁ D₂)).toSubmodule
    (idealMulPresheafHom B S hS X D₁ D₂)
    fun U x ↦ idealMulPresheafHom_mem B S hS X D₁ D₂ U x

/-- The morphism `idealMulToSumPresheaf` followed by the inclusion of `𝓘_{D₁+D₂}` is
`idealMulPresheafHom`. -/
theorem idealMulToSumPresheaf_comp_ι :
    idealMulToSumPresheaf B S hS X D₁ D₂ ≫
        valPresheafMap (structureCommRings B S hS X) (structureRingSheaf B S hS X).property
          (definingIdealSheaf B S hS X (sumClosedSubspaces B S hS X D₁ D₂)).ι =
      idealMulPresheafHom B S hS X D₁ D₂ :=
  rfl

/-- The multiplication `𝓘_{D₁} ⊗_{𝒪_X} 𝓘_{D₂} ⟶ 𝓘_{D₁+D₂}`, as a morphism of `𝒪_X`-modules. -/
def sumIdealHom :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
          ⟨(structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
            ((structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
            ((structureRingSheaf B S hS X).property)⟩).obj
          ((idealSheafOfModules B S hS X D₁))).obj ((idealSheafOfModules B S hS X D₂))) ⟶
      idealSheafOfModules B S hS X (sumClosedSubspaces B S hS X D₁ D₂) :=
  ((structureSheafificationAdjunction (structureCommRings B S hS X)
    (structureRingSheaf B S hS X).property).homEquiv _ _).symm
      (idealMulToSumPresheaf B S hS X D₁ D₂)

/-- The unit of sheafification followed by `sumIdealHom` is `idealMulToSumPresheaf`. -/
theorem toSheafify_comp_sumIdealHom :
    (structureSheafificationAdjunction (structureCommRings B S hS X)
        (structureRingSheaf B S hS X).property).unit.app
        (modulePresheaf B S hS X (idealSheafOfModules B S hS X D₁) ⊗
          modulePresheaf B S hS X (idealSheafOfModules B S hS X D₂) :
            PresheafOfModules.{u} (ringPresheaf (structureCommRings B S hS X))) ≫
      (sumIdealHom B S hS X D₁ D₂).val = idealMulToSumPresheaf B S hS X D₁ D₂ :=
  DCAG.SheafOfModules.unit_comp_homEquiv_symm_val _ _ _

end Multiplication

/-- The unit of sheafification followed by the left unitor of `𝒪_X`-modules is the left unitor of
presheaves of modules. -/
theorem toSheafify_comp_tensorProductLeftUnitor
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X)) :
    (structureSheafificationAdjunction (structureCommRings B S hS X)
        (structureRingSheaf B S hS X).property).unit.app
        (modulePresheaf B S hS X (SheafOfModules.unit (structureRingSheaf B S hS X)) ⊗
          modulePresheaf B S hS X M :
            PresheafOfModules.{u} (ringPresheaf (structureCommRings B S hS X))) ≫
      (tensorProductLeftUnitor (structureCommRings B S hS X)
        (structureRingSheaf B S hS X).property M).hom.val =
      (λ_ (modulePresheaf B S hS X M)).hom := by
  have h : (tensorProductLeftUnitor (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property M).hom =
      ((structureSheafificationAdjunction (structureCommRings B S hS X)
        (structureRingSheaf B S hS X).property).homEquiv _ M).symm
          (λ_ (modulePresheaf B S hS X M)).hom :=
    ((structureSheafificationAdjunction (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property).homEquiv_counit _ _ _).symm
  rw [h]
  exact DCAG.SheafOfModules.unit_comp_homEquiv_symm_val _ _ _

section Comparison

variable (D₁ D₂ : ClosedSubspaces B S hS X.1)

/-- The unit of sheafification followed by `definingIdealTensorMul` is `idealMulPresheafHom`. -/
theorem toSheafify_comp_definingIdealTensorMul :
    (structureSheafificationAdjunction (structureCommRings B S hS X)
        (structureRingSheaf B S hS X).property).unit.app
        (modulePresheaf B S hS X (idealSheafOfModules B S hS X D₁) ⊗
          modulePresheaf B S hS X (idealSheafOfModules B S hS X D₂) :
            PresheafOfModules.{u} (ringPresheaf (structureCommRings B S hS X))) ≫
      (definingIdealTensorMul B S hS X D₁ D₂).val =
      idealMulPresheafHom B S hS X D₁ D₂ := by
  have h1 := ((structureSheafificationAdjunction (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property).unit.naturality
      (valPresheafMap (structureCommRings B S hS X) (structureRingSheaf B S hS X).property
            (definingIdealSheaf B S hS X D₁).ι ⊗ₘ
          𝟙 (modulePresheaf B S hS X (idealSheafOfModules B S hS X D₂)) :
        (modulePresheaf B S hS X (idealSheafOfModules B S hS X D₁) ⊗
            modulePresheaf B S hS X (idealSheafOfModules B S hS X D₂)) ⟶
          (modulePresheaf B S hS X (SheafOfModules.unit (structureRingSheaf B S hS X)) ⊗
            modulePresheaf B S hS X (idealSheafOfModules B S hS X D₂)))).symm
  have h2 := toSheafify_comp_tensorProductLeftUnitor B S hS X
    (idealSheafOfModules B S hS X D₂)
  refine Eq.trans (Eq.trans (Category.assoc _ _ _).symm
    (congrArg (fun z ↦ z ≫ ((tensorProductLeftUnitor (structureCommRings B S hS X)
        (structureRingSheaf B S hS X).property (idealSheafOfModules B S hS X D₂)).hom ≫
      (definingIdealSheaf B S hS X D₂).ι).val) h1)) ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine congrArg (fun z ↦ (valPresheafMap (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property (definingIdealSheaf B S hS X D₁).ι ⊗ₘ
    𝟙 (modulePresheaf B S hS X (idealSheafOfModules B S hS X D₂))) ≫ z) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  exact congrArg (fun z ↦ z ≫ valPresheafMap (structureCommRings B S hS X)
    (structureRingSheaf B S hS X).property (definingIdealSheaf B S hS X D₂).ι) h2

/-- The morphism `sumIdealHom` followed by the inclusion of `𝓘_{D₁+D₂}` is
`definingIdealTensorMul`. -/
theorem sumIdealHom_comp_ι :
    sumIdealHom B S hS X D₁ D₂ ≫
        (definingIdealSheaf B S hS X (sumClosedSubspaces B S hS X D₁ D₂)).ι =
      definingIdealTensorMul B S hS X D₁ D₂ := by
  refine hom_ext_of_toSheafify B S hS X
    (Eq.trans ?_ (toSheafify_comp_definingIdealTensorMul B S hS X D₁ D₂).symm)
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun z ↦ z ≫ valPresheafMap (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property
      (definingIdealSheaf B S hS X (sumClosedSubspaces B S hS X D₁ D₂)).ι)
    (toSheafify_comp_sumIdealHom B S hS X D₁ D₂)) ?_
  exact idealMulToSumPresheaf_comp_ι B S hS X D₁ D₂

/-- If `D₂` is an effective Cartier divisor, the multiplication `𝓘_{D₁} ⊗_{𝒪_X} 𝓘_{D₂} ⟶ 𝒪_X` is a
monomorphism. -/
theorem mono_definingIdealTensorMul (hD₂ : IsEffectiveCartierDivisor B S hS X D₂) :
    Mono (definingIdealTensorMul B S hS X D₁ D₂) := by
  have hinv : DCAG.SheafOfModules.IsInvertible (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property (idealSheafOfModules B S hS X D₂) := hD₂
  have heq : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ⟨(structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        (structureCommRings B S hS X) (forget₂ CommRingCat RingCat)
        (structureRingSheaf B S hS X).property⟩).flip.obj
      (idealSheafOfModules B S hS X D₂)).IsEquivalence :=
    DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor
      (structureCommRings B S hS X) (structureRingSheaf B S hS X).property
      (idealSheafOfModules B S hS X D₂)
  have hmi₁ : Mono (definingIdealSheaf B S hS X D₁).ι := inferInstance
  have hmi₂ : Mono (definingIdealSheaf B S hS X D₂).ι := inferInstance
  have h1 : Mono ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ⟨(structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        (structureCommRings B S hS X) (forget₂ CommRingCat RingCat)
        (structureRingSheaf B S hS X).property⟩).map (definingIdealSheaf B S hS X D₁).ι).app
      (idealSheafOfModules B S hS X D₂))) := by
    rw [← tensorRightFunctor_map_ι B S hS X D₁ D₂]
    exact @Functor.map_mono _ _ _ _ _ (Functor.preservesMonomorphisms_of_adjunction
      (@Functor.asEquivalence _ _ _ _ _ heq).symm.toAdjunction) _ _
      (definingIdealSheaf B S hS X D₁).ι hmi₁
  exact @mono_comp _ _ _ _ _ _ h1 _
    (@mono_comp _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_hom _)) _ hmi₂)

/-- If `D₂` is an effective Cartier divisor, the image of the multiplication
`𝓘_{D₁} ⊗_{𝒪_X} 𝓘_{D₂} ⟶ 𝒪_X` is `𝓘_{D₁+D₂}`. -/
theorem monoRange_definingIdealTensorMul (hD₂ : IsEffectiveCartierDivisor B S hS X D₂) :
    (DCAG.SheafOfModules.monoRange (definingIdealTensorMul B S hS X D₁ D₂)
          (mono_definingIdealTensorMul B S hS X D₁ D₂ hD₂) :
        (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule) =
      definingIdealSheaf B S hS X (sumClosedSubspaces B S hS X D₁ D₂) := by
  refine le_antisymm (DCAG.SheafOfModules.monoRange_le _ _ _ (sumIdealHom B S hS X D₁ D₂)
    (sumIdealHom_comp_ι B S hS X D₁ D₂)) ?_
  refine structureSubmodule_le_of_forall_isAffine_hom B S hS X (sumAtlasChart B S hS X)
    (sumAtlasChart_isSurjective B S hS X) _ _ fun A hA mA ↦ ?_
  have hAff : IsAffine ((BigFppfOver.toScheme B S hS).obj A.1.left) := hA
  refine le_of_eq_of_le
    (definingIdealAt_sumClosedSubspaces_of_isAffine B S hS X D₁ D₂ A mA) ?_
  refine Ideal.mul_le.2 fun a ha b hb ↦ ?_
  exact ⟨_, congrArg (fun φ ↦ (φ.app (op A)).hom
      ((⟨a, ha⟩ : (modulePresheaf B S hS X (idealSheafOfModules B S hS X D₁)).obj (op A)) ⊗ₜ
        (⟨b, hb⟩ : (modulePresheaf B S hS X (idealSheafOfModules B S hS X D₂)).obj (op A))))
    (toSheafify_comp_definingIdealTensorMul B S hS X D₁ D₂)⟩

/-- If `D₂` is an effective Cartier divisor, the multiplication `𝓘_{D₁} ⊗_{𝒪_X} 𝓘_{D₂} ⟶ 𝓘_{D₁+D₂}`
is an isomorphism. -/
theorem isIso_sumIdealHom (hD₂ : IsEffectiveCartierDivisor B S hS X D₂) :
    IsIso (sumIdealHom B S hS X D₁ D₂) := by
  have hmono := mono_definingIdealTensorMul B S hS X D₁ D₂ hD₂
  have hN := monoRange_definingIdealTensorMul B S hS X D₁ D₂ hD₂
  have hmi : Mono (definingIdealSheaf B S hS X
    (sumClosedSubspaces B S hS X D₁ D₂)).ι := inferInstance
  have h1 : ((DCAG.SheafOfModules.monoRangeIso
        (definingIdealTensorMul B S hS X D₁ D₂) hmono).hom ≫
      (eqToIso (congrArg SheafOfModules.Submodule.toSheafOfModules hN)).hom) ≫
      (definingIdealSheaf B S hS X (sumClosedSubspaces B S hS X D₁ D₂)).ι =
      definingIdealTensorMul B S hS X D₁ D₂ := by
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (congrArg (fun z ↦ (DCAG.SheafOfModules.monoRangeIso
        (definingIdealTensorMul B S hS X D₁ D₂) hmono).hom ≫ z)
      (DCAG.SheafOfModules.submodule_eqToIso_hom_ι hN)) ?_
    exact DCAG.SheafOfModules.monoRangeIso_hom_ι _ hmono
  have key := (cancel_mono (definingIdealSheaf B S hS X
    (sumClosedSubspaces B S hS X D₁ D₂)).ι).1
      ((sumIdealHom_comp_ι B S hS X D₁ D₂).trans h1.symm)
  rw [key]
  exact IsIso.comp_isIso' (Iso.isIso_hom _) (Iso.isIso_hom _)

/-- The multiplication `𝓘_{D₁} ⊗_{𝒪_X} 𝓘_{D₂} ≅ 𝓘_{D₁+D₂}` for an effective Cartier divisor `D₂`. -/
def sumIdealIso (hD₂ : IsEffectiveCartierDivisor B S hS X D₂) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
          ⟨(structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
            ((structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
            ((structureRingSheaf B S hS X).property)⟩).obj
          ((idealSheafOfModules B S hS X D₁))).obj ((idealSheafOfModules B S hS X D₂))) ≅
      idealSheafOfModules B S hS X (sumClosedSubspaces B S hS X D₁ D₂) :=
  haveI := isIso_sumIdealHom B S hS X D₁ D₂ hD₂
  asIso (sumIdealHom B S hS X D₁ D₂)

/-- The sum of two effective Cartier divisors on an algebraic space is an effective Cartier
divisor. -/
@[stacks 083V]
theorem isEffectiveCartierDivisor_sumClosedSubspaces
    (hD₁ : IsEffectiveCartierDivisor B S hS X D₁)
    (hD₂ : IsEffectiveCartierDivisor B S hS X D₂) :
    IsEffectiveCartierDivisor B S hS X (sumClosedSubspaces B S hS X D₁ D₂) := by
  have h₁ : DCAG.SheafOfModules.IsInvertible (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property (idealSheafOfModules B S hS X D₁) := hD₁
  have h₂ : DCAG.SheafOfModules.IsInvertible (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property (idealSheafOfModules B S hS X D₂) := hD₂
  have ht : DCAG.SheafOfModules.IsInvertible (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property
      ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
          ((structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
          ((structureRingSheaf B S hS X).property)⟩).obj
        ((idealSheafOfModules B S hS X D₁))).obj ((idealSheafOfModules B S hS X D₂)))) :=
    DCAG.SheafOfModules.tensorProduct_isInvertible (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property _ _
  exact DCAG.SheafOfModules.isInvertible_of_iso (structureCommRings B S hS X)
      (structureRingSheaf B S hS X).property (sumIdealIso B S hS X D₁ D₂ hD₂)

end Comparison

end AlgebraicGeometry.Space

end
