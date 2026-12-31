/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/ZeroSchemeExactSequenceTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleBraidingSelf
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalInduced
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormulaInvertible.Basic
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
import Preliminaries.ModulesOnSites.Sheaf.TensorProductRightExact
import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.Basic

/-!
# The exact sequence of a regular section, twisted by an invertible module

Let `s` be a regular section of an invertible module `L` on a scheme `X`, with zero scheme `i : Z ⟶
X`, and `M` an invertible module. The sequence `0 ⟶ M ⟶ M ⊗ L ⟶ i_* i^* (M ⊗ L) ⟶ 0` given by `s` is
exact.

## Main results

* `AlgebraicGeometry.exists_cokernelIso_unit_zeroScheme_twist`: the cokernel of the product with
  `s`, for every section `s`.
* `AlgebraicGeometry.shortExact_zeroScheme_twist_of_isRegularSection`
* `AlgebraicGeometry.isEquivalence_tensorLeft`: the tensor product with an invertible module is an
  equivalence.

## References

* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
* [Stacks Project, Tag 02OQ](https://stacks.math.columbia.edu/tag/02OQ)
* [Stacks Project, Tag 01WY](https://stacks.math.columbia.edu/tag/01WY)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TopologicalSpace

universe u

namespace AlgebraicGeometry

open DCAG.SheafOfModules (sheafTensorMonoidal sheafTensorSymmetric)

/-- The tensor product of modules on a scheme. -/
local instance schemeModulesMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- The symmetry of the tensor product of modules on a scheme. -/
local instance schemeModulesSymmetric (X : Scheme.{u}) : SymmetricCategory X.Modules :=
  sheafTensorSymmetric X.sheaf.obj X.ringCatSheaf.property

/-- An isomorphism is a monomorphism. The hypothesis is an argument, to be given up to definitional
equality. -/
private theorem mono_of_isIso' {C : Type*} [Category C] {A B : C} (f : A ⟶ B) (hf : IsIso f) :
    Mono f := by
  have := hf
  infer_instance

/-- A functor that preserves monomorphisms preserves the monomorphism `f`. The hypothesis is an
argument, to be given up to definitional equality. -/
private theorem mono_map' {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    [F.PreservesMonomorphisms] {A B : C} (f : A ⟶ B) (hf : Mono f) : Mono (F.map f) := by
  have := hf
  infer_instance

/-- The composite of two monomorphisms is one. The hypotheses are arguments, to be given up to
definitional equality. -/
private theorem mono_comp' {C : Type*} [Category C] {A B D : C} (f : A ⟶ B) (g : B ⟶ D)
    (hf : Mono f) (hg : Mono g) : Mono (f ≫ g) := by
  have := hf
  have := hg
  infer_instance

/-- The tensor product with an invertible module is an equivalence. -/
theorem isEquivalence_tensorLeft (X : Scheme.{u}) (M : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M] :
    (tensorLeft M).IsEquivalence :=
  DCAG.SheafOfModules.tensorLeftFunctor_isEquivalence X.sheaf.obj X.ringCatSheaf.property M

/-- If `h^* g = 0`, then `h^* (M ⊗ g) = 0`, given that the tensor product with `h^* M` preserves
zero morphisms. -/
private theorem pullback_whiskerLeft_eq_zero_of_preservesZeroMorphisms {X Z : Scheme.{u}}
    (h : Z ⟶ X) (M : X.Modules)
    [(tensorLeft ((Scheme.Modules.pullback h).obj M)).PreservesZeroMorphisms]
    {A B : X.Modules} (g : A ⟶ B) (hg : (Scheme.Modules.pullback h).map g = 0) :
    (Scheme.Modules.pullback h).map (M ◁ g) = 0 := by
  let T : Z.Modules × Z.Modules ⥤ Z.Modules := Functor.uncurry.obj
    (DCAG.SheafOfModules.Tensor.sheafTensor ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩)
  let c := DCAG.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom
  let φ : ((M, A) : X.Modules × X.Modules) ⟶ ((M, B) : X.Modules × X.Modules) := (𝟙 M, g)
  have hzero : T.map (((Scheme.Modules.pullback h).map (𝟙 M), (Scheme.Modules.pullback h).map g) :
      ((Scheme.Modules.pullback h).obj M, (Scheme.Modules.pullback h).obj A) ⟶
        ((Scheme.Modules.pullback h).obj M, (Scheme.Modules.pullback h).obj B)) = 0 := by
    rw [hg, CategoryTheory.Functor.map_id]
    exact (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map _ _ _).trans
      (CategoryTheory.Functor.map_zero (tensorLeft ((Scheme.Modules.pullback h).obj M)) _ _)
  have hiso : IsIso (c.app ((M, B) : X.Modules × X.Modules)) :=
    DCAG.RingedSpace.comparisonNatTrans_app_isIso h.toLRSHom.toShHom _
  have hnat : ((Scheme.Modules.pullback h).map (M ◁ g) ≫
      c.app ((M, B) : X.Modules × X.Modules) :
      (Scheme.Modules.pullback h).obj (M ⊗ A) ⟶ T.obj
        ((Scheme.Modules.pullback h).obj M, (Scheme.Modules.pullback h).obj B)) = 0 :=
    (congrArg (fun k ↦ (Scheme.Modules.pullback h).map k ≫ c.app ((M, B) : X.Modules × X.Modules))
      (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map _ (𝟙 M) g).symm).trans
        ((c.naturality φ).trans
          ((congrArg (c.app ((M, A) : X.Modules × X.Modules) ≫ ·) hzero).trans comp_zero))
  exact (mono_of_isIso' _ hiso).right_cancellation _ _ (hnat.trans zero_comp.symm)

/-- If `M` is invertible and `h^* g = 0`, then `h^* (M ⊗ g) = 0`. -/
theorem pullback_whiskerLeft_eq_zero {X Z : Scheme.{u}} (h : Z ⟶ X) (M : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M] {A B : X.Modules}
    (g : A ⟶ B) (hg : (Scheme.Modules.pullback h).map g = 0) :
    (Scheme.Modules.pullback h).map (M ◁ g) = 0 := by
  have : DCAG.SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property
      ((Scheme.Modules.pullback h).obj M) :=
    @DCAG.InvertiblePullback.isInvertible_pullback _ _ h.toLRSHom.toShHom M ‹_›
  have := isEquivalence_tensorLeft Z ((Scheme.Modules.pullback h).obj M)
  exact pullback_whiskerLeft_eq_zero_of_preservesZeroMorphisms h M g hg

/-- Let `i` be a closed immersion. If the composite of `g` and the unit of `i^* ⊣ i_*` is zero, then
`i^* g = 0`. -/
theorem pullback_eq_zero_of_comp_unit_eq_zero {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] {A B : X.Modules} (g : A ⟶ B)
    (hg : g ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app B = 0) :
    (Scheme.Modules.pullback i).map g = 0 := by
  have hnat : (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app A ≫
      (Scheme.Modules.pushforward i).map ((Scheme.Modules.pullback i).map g) =
      g ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app B :=
    Adjunction.unit_naturality _ g
  have h1 : (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app A ≫
      (Scheme.Modules.pushforward i).map ((Scheme.Modules.pullback i).map g) =
      (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app A ≫ 0 := by
    rw [hnat, hg, comp_zero]
  have := DCAG.ClosedImmersion.epi_unit_app i A
  have := DCAG.ClosedImmersion.faithful_pushforward i
  exact ((Scheme.Modules.pushforward i).map_eq_zero_iff).mp ((cancel_epi _).mp h1)

/-- If `i^* g = 0`, then the composite of `g` and the unit of `i^* ⊣ i_*` is zero. -/
theorem comp_unit_eq_zero_of_pullback_eq_zero {X Z : Scheme.{u}} (i : Z ⟶ X) {A B : X.Modules}
    (g : A ⟶ B) (hg : (Scheme.Modules.pullback i).map g = 0) :
    g ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app B = 0 := by
  have hnat : g ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app B =
      (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app A ≫
        (Scheme.Modules.pushforward i).map ((Scheme.Modules.pullback i).map g) :=
    (Adjunction.unit_naturality _ g).symm
  rw [hnat, hg, CategoryTheory.Functor.map_zero, comp_zero]

/-- The tensor product of an invertible module and a direct image is a direct image. -/
theorem essImage_tensor_pushforward {X Z : Scheme.{u}} (i : Z ⟶ X) (N : Z.Modules)
    (M : X.Modules) [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M] :
    (Scheme.Modules.pushforward i).essImage (M ⊗ (Scheme.Modules.pushforward i).obj N) := by
  have : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M := ‹_›
  have pf : ((Scheme.Modules.pushforward i).obj N ⊗ M) ≅
      (Scheme.Modules.pushforward i).obj (N ⊗ (Scheme.Modules.pullback i).obj M) :=
    DCAG.ProjectionFormula.projectionFormulaIso i.toLRSHom.toShHom N M
  exact ⟨_, ⟨(β_ M ((Scheme.Modules.pushforward i).obj N) ≪≫ pf).symm⟩⟩

/-- The composite of the product with `s` and the restriction to the zero scheme of `s` is zero,
given that `M ⊗ -` preserves the morphisms with pullback zero. -/
private theorem tensorSection_comp_unit_zeroScheme_eq_zero_of_whisker (X : Scheme.{u})
    (L : X.Modules) [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : L.sections) (M : X.Modules)
    (hM : ∀ {A B : X.Modules} (g : A ⟶ B),
      (Scheme.Modules.pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι).map g = 0 →
        (Scheme.Modules.pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι).map (M ◁ g) = 0) :
    ((ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm s) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction
        (zeroScheme X L (s.eval (op ⊤))).subschemeι).unit.app (M ⊗ L) = 0 := by
  refine comp_unit_eq_zero_of_pullback_eq_zero _ _ ?_
  have hw := hM _ (pullback_eq_zero_of_comp_unit_eq_zero _ _
    (section_comp_unit_zeroScheme_eq_zero X L s))
  refine (CategoryTheory.Functor.map_comp _ (ρ_ M).inv (M ◁ L.unitHomEquiv.symm s)).trans ?_
  exact (congrArg (fun k ↦ (Scheme.Modules.pullback
    (zeroScheme X L (s.eval (op ⊤))).subschemeι).map (ρ_ M).inv ≫ k) hw).trans comp_zero

/-- The cokernel of the product with `s` on `M ⊗ L` is a direct image from the zero scheme of `s`,
given that `M ⊗ i_* i^* L` is one and `M ⊗ -` is right exact. -/
private theorem isIso_unit_app_cokernel_tensorSection_of_essImage (X : Scheme.{u})
    (L : X.Modules) [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : L.sections) (M : X.Modules) [(tensorLeft M).PreservesZeroMorphisms]
    [PreservesFiniteColimits (tensorLeft M)]
    (hess : (Scheme.Modules.pushforward (zeroScheme X L (s.eval (op ⊤))).subschemeι).essImage
      (M ⊗ (Scheme.Modules.pushforward (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj
        ((Scheme.Modules.pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj L))) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction
        (zeroScheme X L (s.eval (op ⊤))).subschemeι).unit.app
      (cokernel ((ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm s))) := by
  obtain ⟨e, -⟩ := exists_cokernelIso_unit_zeroScheme X L s
  have ecok : cokernel ((ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm s) ≅
      M ⊗ (Scheme.Modules.pushforward (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj
        ((Scheme.Modules.pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj L) :=
    cokernelEpiComp (ρ_ M).inv (M ◁ L.unitHomEquiv.symm s) ≪≫
      (PreservesCokernel.iso (tensorLeft M) (L.unitHomEquiv.symm s)).symm ≪≫
        (tensorLeft M).mapIso e
  have := DCAG.ClosedImmersion.full_pushforward
    (zeroScheme X L (s.eval (op ⊤))).subschemeι
  have := DCAG.ClosedImmersion.faithful_pushforward
    (zeroScheme X L (s.eval (op ⊤))).subschemeι
  obtain ⟨N, ⟨eN⟩⟩ := hess
  exact (Adjunction.isIso_unit_app_iff_mem_essImage _).mpr ⟨N, ⟨eN ≪≫ ecok.symm⟩⟩

/-- The composite of the product with `s` on `M ⊗ L` and the restriction to the zero scheme of `s`
is zero. -/
theorem tensorSection_comp_unit_zeroScheme_eq_zero (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (M : X.Modules) [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M] :
    ((ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm s) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction
        (zeroScheme X L (s.eval (op ⊤))).subschemeι).unit.app (M ⊗ L) = 0 := by
  refine tensorSection_comp_unit_zeroScheme_eq_zero_of_whisker X L s M ?_
  exact fun g hg ↦ pullback_whiskerLeft_eq_zero _ M g hg

/-- The cokernel of the product with `s` on `M ⊗ L` is a direct image from the zero scheme of `s`.
-/
theorem isIso_unit_app_cokernel_tensorSection (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (M : X.Modules) [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M] :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction
        (zeroScheme X L (s.eval (op ⊤))).subschemeι).unit.app
      (cokernel ((ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm s))) := by
  have := isEquivalence_tensorLeft X M
  exact isIso_unit_app_cokernel_tensorSection_of_essImage X L s M
    (essImage_tensor_pushforward _ _ M)

/-- Let `i` be the inclusion of the zero scheme of a section `s` of `L`, and `M` invertible. The
cokernel of the product with `s` from `M` to `M ⊗ L` is `i_* i^* (M ⊗ L)`. -/
theorem exists_cokernelIso_unit_zeroScheme_twist (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (M : X.Modules) [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M] :
    let i := (zeroScheme X L (s.eval (op ⊤))).subschemeι
    ∃ e : cokernel ((ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm s) ≅
        (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj (M ⊗ L)),
      cokernel.π ((ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm s) ≫ e.hom =
        (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (M ⊗ L) := by
  dsimp only
  have := isIso_unit_app_cokernel_tensorSection X L s M
  exact exists_cokernelIso_of_isIso_unit_app
    (Scheme.Modules.pullbackPushforwardAdjunction (zeroScheme X L (s.eval (op ⊤))).subschemeι) _
    (tensorSection_comp_unit_zeroScheme_eq_zero X L s M)

/-- Let `i` be the inclusion of the zero scheme of a regular section `s` of `L`, and `M` invertible.
The sequence `0 ⟶ M ⟶ M ⊗ L ⟶ i_* i^* (M ⊗ L) ⟶ 0` is exact. -/
theorem shortExact_zeroScheme_twist_of_isRegularSection (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hs : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s) (M : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M] :
    let i := (zeroScheme X L (s.eval (op ⊤))).subschemeι
    let f : M ⟶ M ⊗ L := (ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm s
    let g : M ⊗ L ⟶ (Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pullback i).obj (M ⊗ L)) :=
      (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (M ⊗ L)
    ∃ h : f ≫ g = 0, (ShortComplex.mk f g h).ShortExact := by
  dsimp only
  have := isEquivalence_tensorLeft X M
  have hmono : Mono ((ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm s) :=
    mono_comp' _ _ (mono_of_isIso' _ inferInstance)
      (mono_map' (tensorLeft M) (L.unitHomEquiv.symm s) hs)
  obtain ⟨e, he⟩ := exists_cokernelIso_unit_zeroScheme_twist X L s M
  exact ShortComplex.shortExact_of_cokernelIso _ hmono e he

end AlgebraicGeometry

end
