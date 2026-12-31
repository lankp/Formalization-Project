/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CartesianImpliesQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InternalHomFreeBaseCase
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentLocality
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# Generators of a cartesian module on an affine étale chart

## Main definitions

* `SheafOfModules.liftUnitPresentation`: the structure sheaf with sections in the universe of global
  presentations.
* `SheafOfModules.liftSectionHomPresentation.`: the morphism from the structure sheaf to `N` of a
  global section of `N`.
* `AlgebraicGeometry.Space.chartGeneratorsIndex`: the index set of the canonical generators of `G`
  over `V`: the sections of `G` over `V`.
* `AlgebraicGeometry.Space.chartGeneratorsSource`: the coproduct of copies of the structure sheaf
  over the sections of `G` over `V`.
* `AlgebraicGeometry.Space.chartGenerators`: the morphism from `chartGeneratorsSource V G` to `G`
  over `V` that is given on a copy by its section.

## Main results

* `DCAG.PresheafOfModules.isLocallySurjective_of_surjective_of_isCoverDense.`: a morphism of
  presheaves of modules that is surjective on the image of a cover-dense functor is locally
  surjective.
* `SheafOfModules.hasGlobalPresentation_of_epi_kernelLift`: an epimorphism from a coproduct of
  copies of `R`, with its kernel the image of such a coproduct, is a global presentation.
* `SheafOfModules.liftSectionHomPresentation_val_app_apply.`: a morphism of presheaves of modules
  that is surjective on the image of a cover-dense functor is locally surjective.
* `SheafOfModules.uliftForPresentation_up_sum.`: a morphism of presheaves of modules that is
  surjective on the image of a cover-dense functor is locally surjective.
* `AlgebraicGeometry.Space.isCoverDense_affineChartsOver`: the affine étale charts over a chart are
  cover-dense.
* `AlgebraicGeometry.Space.isQuasiCompactObject_over_of_isAffine`: an affine chart over `V` is
  quasi-compact in the localization at `V`.
* `AlgebraicGeometry.Space.iota_comp_chartGenerators`: the morphism `chartGenerators V G` on the
  copy of a section is the morphism of this section.
* `AlgebraicGeometry.Space.mem_range_chartGenerators_app`: the restriction of a section of `G` over
  `V` lies in the image of `chartGenerators V G`.
* `AlgebraicGeometry.Space.surjective_chartGenerators_app`: for a module cartesian on affine charts,
  `chartGenerators V G` is surjective on the sections over an affine chart.
* `AlgebraicGeometry.Space.epi_chartGenerators`: for a module cartesian on affine charts,
  `chartGenerators V G` is an epimorphism.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules

namespace DCAG.PresheafOfModules

/-- A morphism of presheaves of modules that is surjective on the image of a cover-dense functor is
locally surjective. -/
theorem isLocallySurjective_of_surjective_of_isCoverDense.{m, r, v₁, u₁, v₂, u₂}
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (K : GrothendieckTopology D) (Φ : C ⥤ D) (hΦ : Φ.IsCoverDense K)
    {O : Dᵒᵖ ⥤ RingCat.{r}} {M N : _root_.PresheafOfModules.{m} O} (f : M ⟶ N)
    (h : ∀ X : C, Function.Surjective (f.app (op (Φ.obj X)))) :
    Presheaf.IsLocallySurjective K ((_root_.PresheafOfModules.toPresheaf O).map f) := by
  refine ⟨fun {Z} y ↦ K.superset_covering ?_ (hΦ.is_cover Z)⟩
  rintro T _ ⟨⟨A, lift, map, rfl⟩⟩
  exact (Presheaf.imageSieve ((_root_.PresheafOfModules.toPresheaf O).map f) y).downward_closed
    (h A (N.map map.op y)) lift

end DCAG.PresheafOfModules

namespace SheafOfModules

universe u v r m

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- An epimorphism from a coproduct of copies of `R`, with its kernel the image of such a coproduct,
is a global presentation. -/
theorem hasGlobalPresentation_of_epi_kernelLift
    [HasSheafify J AddCommGrpCat.{max u v r m}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v r m}] {M : SheafOfModules.{m} R}
    {I K : Type (max u v r m)} {P Q : SheafOfModules.{max u v r m} R}
    {ι : ∀ _ : I, uliftForPresentation.{u, v, r, r, max u v m} (unit R) ⟶ P}
    {κ : ∀ _ : K, uliftForPresentation.{u, v, r, r, max u v m} (unit R) ⟶ Q}
    (hP : IsColimit (Cofan.mk P ι)) (hQ : IsColimit (Cofan.mk Q κ))
    (a : Q ⟶ P) (b : P ⟶ uliftForPresentation.{u, v, r, m, max u v r} M)
    (hab : a ≫ b = 0) [Epi b] (hq : Epi (kernel.lift b a hab)) :
    HasGlobalPresentation M := by
  refine ⟨I, K, P, Q, ι, κ, ⟨hP⟩, ⟨hQ⟩, a, b, hab, ⟨?_⟩⟩
  exact ((ShortComplex.exact_iff_epi_kernel_lift (ShortComplex.mk a b hab)).2 hq).gIsCokernel

/-- The structure sheaf with sections in the universe of global presentations. -/
noncomputable abbrev liftUnitPresentation (R : Sheaf J RingCat.{r}) :
    SheafOfModules.{max u v r m} R :=
  uliftForPresentation.{u, v, r, r, max u v m} (unit R)

/-- The morphism from the structure sheaf to `N` of a global section of `N`. -/
noncomputable def liftSectionHomPresentation.{t} {N : SheafOfModules.{m} R} (σ : N.sections) :
    uliftForPresentation.{u, v, r, r, max u v m t} (unit R) ⟶
      uliftForPresentation.{u, v, r, m, max u v r t} N where
  val := (DCAG.SheafOfModules.uliftUnitHomEquiv.{u, v, r, max u v m t}
    (uliftForPresentation.{u, v, r, m, max u v r t} N)).symm
      (PresheafOfModules.sectionsMk (fun X ↦ ULift.up (σ.eval X))
        (fun _ _ f ↦ congrArg ULift.up (σ.property f)))

/-- The morphism `liftSectionHomPresentation σ` sends `a` to `a • σ`. -/
theorem liftSectionHomPresentation_val_app_apply.{t} {N : SheafOfModules.{m} R}
    (σ : N.sections) (X : Cᵒᵖ)
    (a : (uliftForPresentation.{u, v, r, r, max u v m t} (unit R)).val.obj X) :
    (liftSectionHomPresentation.{u, v, r, m, t} σ).val.app X a =
      (ULift.up ((ULift.down a : R.obj.obj X) • σ.eval X) :
        (uliftForPresentation.{u, v, r, m, max u v r t} N).val.obj X) := rfl

/-- The change of universe of the sections of a module is additive. -/
theorem uliftForPresentation_up_sum.{t} (N : SheafOfModules.{m} R) (X : Cᵒᵖ) {ι : Type*}
    (s : Finset ι) (y : ι → N.val.obj X) :
    (ULift.up (∑ i ∈ s, y i) : (uliftForPresentation.{u, v, r, m, t} N).val.obj X) =
      ∑ i ∈ s, (ULift.up (y i) : (uliftForPresentation.{u, v, r, m, t} N).val.obj X) :=
  map_sum (AddEquiv.ulift.symm : N.val.obj X ≃+ ULift.{t} (N.val.obj X)) y s

end SheafOfModules

namespace AlgebraicGeometry.Space

universe u m

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-! ### Sheafification on a slice at the presentation universe -/

/-! ### Cover density of the affine charts in a slice -/

/-- The affine étale charts over a chart are cover-dense. -/
theorem isCoverDense_affineChartsOver (hF' : IsAlgebraicSpace B S hS F)
    (V : (smallEtaleRingedSite B S hS F hF).C) :
    (ObjectProperty.ι (fun Z : Over V ↦ IsAffineChart B S hS F Z.left)).IsCoverDense
      ((smallEtaleRingedSite B S hS F hF).J.over V) := by
  refine ⟨fun Z ↦ ?_⟩
  rw [GrothendieckTopology.mem_over_iff]
  refine (smallEtaleRingedSite B S hS F hF).J.superset_covering ?_
    ((AffineEtale.inclusion_isSpecialCocontinuous B S hS F hF').2.isCoverDense'.is_cover Z.left)
  rintro T g ⟨⟨A, lift, map, fac⟩⟩
  rw [Sieve.overEquiv_iff]
  exact ⟨⟨⟨Over.mk (map ≫ Z.hom), A.property⟩,
    Over.homMk lift ((Category.assoc lift map Z.hom).symm.trans
      (congrArg (fun k ↦ k ≫ Z.hom) fac)),
    Over.homMk map rfl, Over.OverMorphism.ext fac⟩⟩

/-! ### Quasi-compactness of the affine objects of a slice -/

/-- An affine chart over `V` is quasi-compact in the localization at `V`. -/
theorem isQuasiCompactObject_over_of_isAffine
    (V : (smallEtaleRingedSite B S hS F hF).C) (Z : Over V)
    (hZ : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj Z.left)) :
    ((smallEtaleRingedSite B S hS F hF).J.over V).IsQuasiCompactObject Z := by
  intro 𝒰 h𝒰
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows] at h𝒰
  obtain ⟨𝒱, φ, h𝒱, hfin⟩ := isQuasiCompactObject_of_isAffine B S hS F Z.left hZ
    ⟨𝒰.I₀, fun i ↦ (𝒰.X i).left, fun i ↦ (𝒰.f i).left⟩ h𝒰
  refine ⟨⟨𝒱.I₀, fun j ↦ Over.mk (𝒱.f j ≫ Z.hom), fun j ↦ Over.homMk (𝒱.f j) rfl⟩,
    ⟨φ.s₀, fun j ↦ Over.homMk (φ.h₀ j) ?_, fun j ↦ ?_⟩, ?_, hfin⟩
  · refine (congrArg (fun k ↦ φ.h₀ j ≫ k) (Over.w (𝒰.f (φ.s₀ j))).symm).trans ?_
    exact (Category.assoc (φ.h₀ j) (𝒰.f (φ.s₀ j)).left Z.hom).symm.trans
      (congrArg (fun k ↦ k ≫ Z.hom) (φ.w₀ j))
  · exact Over.OverMorphism.ext (φ.w₀ j)
  · rwa [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]

/-- A morphism of modules on the localization at `V` that is surjective over the affine charts is an
epimorphism. -/
private theorem epi_of_surjective_app_affineChartsOver.{w} (hF' : IsAlgebraicSpace B S hS F)
    (V : (smallEtaleRingedSite B S hS F hF).C)
    {M N : SheafOfModules.{w}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O).over V)}
    (f : M ⟶ N)
    (h : ∀ Z : Over V, IsAffineChart B S hS F Z.left → Function.Surjective (f.val.app (op Z))) :
    Epi f := by
  have hls := DCAG.PresheafOfModules.isLocallySurjective_of_surjective_of_isCoverDense
    ((smallEtaleRingedSite B S hS F hF).J.over V)
    (ObjectProperty.ι (fun Z : Over V ↦ IsAffineChart B S hS F Z.left))
    (isCoverDense_affineChartsOver hF' V) f.val fun A ↦ h A.obj A.property
  have hsls : Sheaf.IsLocallySurjective
      ((_root_.SheafOfModules.toSheaf.{w}
        (((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)).over V)).map f) := hls
  exact (_root_.SheafOfModules.toSheaf.{w}
    (((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS F hF).O)).over V)).epi_of_epi_map inferInstance

/-! ### The canonical presentation at the presentation universe -/

section Presentation

variable (V : (smallEtaleRingedSite B S hS F hF).C)

variable
  [HasSheafify ((smallEtaleRingedSite B S hS F hF).J.over V) AddCommGrpCat.{max (u + 1) m}]
  [((smallEtaleRingedSite B S hS F hF).J.over V).WEqualsLocallyBijective
    AddCommGrpCat.{max (u + 1) m}]

/-- The index set of the canonical generators of `G` over `V`: the sections of `G` over `V`. -/
abbrev chartGeneratorsIndex (G : Modules.{u, m} B S hS F hF) : Type (max (u + 1) m) :=
  ULift.{u + 1} (G.val.obj (op V))

/-- The coproduct of copies of the structure sheaf over the sections of `G` over `V`. -/
noncomputable abbrev chartGeneratorsSource (G : Modules.{u, m} B S hS F hF) :
    SheafOfModules.{max (u + 1) m}
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V) :=
  ∐ (fun _ : chartGeneratorsIndex V G ↦ _root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
    (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V))

/-- The morphism from `chartGeneratorsSource V G` to `G` over `V` that is given on a copy by its
section. -/
noncomputable def chartGenerators (G : Modules.{u, m} B S hS F hF) :
    chartGeneratorsSource V G ⟶
      _root_.SheafOfModules.uliftForPresentation.{u + 1, u, u, m, u + 1} (G.over V) :=
  Cofan.IsColimit.desc
    (coproductIsCoproduct (fun _ : chartGeneratorsIndex V G ↦
      _root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
        (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)))
    (fun i ↦ _root_.SheafOfModules.liftSectionHomPresentation.{u + 1, u, u, m, u}
      ((DCAG.SheafOfModules.sectionsOverEquivFreeUniverse G V).symm i.down))

/-- The morphism `chartGenerators V G` on the copy of a section is the morphism of this section. -/
theorem iota_comp_chartGenerators (G : Modules.{u, m} B S hS F hF)
    (x : G.val.obj (op V)) :
    Sigma.ι (fun _ : chartGeneratorsIndex V G ↦
        _root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
        (((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)).over V)) (ULift.up x) ≫
        chartGenerators V G =
      _root_.SheafOfModules.liftSectionHomPresentation.{u + 1, u, u, m, u}
        ((DCAG.SheafOfModules.sectionsOverEquivFreeUniverse G V).symm x) :=
  Cofan.IsColimit.fac
    (coproductIsCoproduct (fun _ : chartGeneratorsIndex V G ↦
      _root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
        (((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)).over V))) _ (ULift.up x)

/-- The restriction of a section of `G` over `V` lies in the image of `chartGenerators V G`. -/
theorem mem_range_chartGenerators_app (G : Modules.{u, m} B S hS F hF) (Z : Over V)
    (x : G.val.obj (op V)) :
    ULift.up (G.val.map (Z.hom.op) x) ∈
      LinearMap.range ((chartGenerators V G).val.app (op Z)).hom := by
  have h : (Sigma.ι (fun _ : chartGeneratorsIndex V G ↦
        _root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
          (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V))
        (ULift.up x)).val.app (op Z) ≫ (chartGenerators V G).val.app (op Z) =
      (_root_.SheafOfModules.liftSectionHomPresentation.{u + 1, u, u, m, u}
        ((DCAG.SheafOfModules.sectionsOverEquivFreeUniverse G V).symm x)).val.app (op Z) := by
    rw [← _root_.PresheafOfModules.comp_app, ← _root_.SheafOfModules.comp_val,
      iota_comp_chartGenerators]
  refine ⟨(Sigma.ι (fun _ : chartGeneratorsIndex V G ↦
      _root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
        (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V))
    (ULift.up x)).val.app (op Z)
    (ULift.up (1 : chartRing B S hS F hF Z.left) :
      (_root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
        (((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)).over V)).val.obj (op Z)), ?_⟩
  refine (congrArg (fun k : _ ⟶ (_root_.SheafOfModules.uliftForPresentation.{u + 1, u, u, m, u + 1}
      (G.over V)).val.obj (op Z) =>
    ConcreteCategory.hom k
      (ULift.up (1 : chartRing B S hS F hF Z.left) :
        (_root_.SheafOfModules.liftUnitPresentation.{u + 1, u, u, m}
          (((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS F hF).O)).over V)).val.obj (op Z)))
    h).trans ?_
  exact ULift.ext (one_smul (chartRing B S hS F hF Z.left)
    (G.val.map (Z.hom.op) x))

/-- For a module cartesian on affine charts, `chartGenerators V G` is surjective on the sections
over an affine chart. -/
theorem surjective_chartGenerators_app (G : Modules.{u, m} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G)
    (hV : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V))
    (Z : Over V)
    (hZ : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj Z.left)) :
    Function.Surjective ((chartGenerators V G).val.app (op Z)) := by
  have hspan := (surjective_sectionsBaseChange_iff G Z.hom).1
    (hG V Z.left hV hZ Z.hom).2
  set rg := LinearMap.range ((chartGenerators V G).val.app (op Z)).hom
  set T : Submodule (chartRing B S hS F hF Z.left) (G.val.obj (op Z.left)) :=
    { carrier := {w : (G.val.obj (op Z.left) : Type m) |
        (ULift.up w : (_root_.SheafOfModules.uliftForPresentation.{u + 1, u, u, m, u + 1}
          (G.over V)).val.obj (op Z)) ∈ rg}
      zero_mem' := Submodule.zero_mem rg
      add_mem' := fun ha hb ↦ Submodule.add_mem rg ha hb
      smul_mem' := fun c _ hw ↦ Submodule.smul_mem rg c hw }
  have htop : T = ⊤ := by
    refine eq_top_iff.2 (le_trans hspan.ge (Submodule.span_le.2 ?_))
    rintro w ⟨x, rfl⟩
    exact mem_range_chartGenerators_app V G Z x
  intro y
  have hy : (ULift.down y : (G.val.obj (op Z.left) : Type m)) ∈ T :=
    htop ▸ Submodule.mem_top
  exact ⟨_, hy.choose_spec⟩

/-- For a module cartesian on affine charts, `chartGenerators V G` is an epimorphism. -/
theorem epi_chartGenerators (G : Modules.{u, m} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G)
    (hV : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V)) :
    Epi (chartGenerators V G) := by
  exact epi_of_surjective_app_affineChartsOver.{u, max (u + 1) m} hF V _ fun A hA ↦
    surjective_chartGenerators_app V G hG hV A hA

end Presentation

end AlgebraicGeometry.Space

end
