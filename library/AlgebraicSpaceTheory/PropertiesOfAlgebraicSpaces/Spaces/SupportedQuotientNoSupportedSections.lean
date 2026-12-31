/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SupportedQuotientNoSupportedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SectionsWithSupport
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowup
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformUniversalProperty
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsPushforward
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleImageFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAtGeometricPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPartRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompIsoEtaleRestriction
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import SchemeTheory.Varieties.Geometrically.Reduced
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The quotient by the sections supported on a closed subset has no supported sections

Let `X` be an algebraic space, `T` a closed subset of its points and `F` an `𝒪_X`-module.

## Main results

* `AlgebraicGeometry.Space.sectionSupportedIn_of_restrict_eq_zero_of_imageInOpen` and
  `AlgebraicGeometry.Space.restrict_eq_zero_of_sectionSupportedIn_of_imageInOpen`: a section of `F`
  over a chart is supported on `T` exactly when it vanishes on every subchart over `Tᶜ`.
* `AlgebraicGeometry.Space.exists_factorisation_smallEtalePostcomp`: a chart of `X` that factors
  through an étale `j : V ⟶ X` comes from a chart of `V`.
* `AlgebraicGeometry.Space.kernelSectionsSupportedIn_etaleModulePullbackAdjunction_unit`: the unit
  `F ⟶ j_*(F|_V)` kills only sections supported on `T`, if `V` contains every point outside `T`.
* `AlgebraicGeometry.Space.supportedSectionsSubmodule_ι_eq_zero`: no nonzero section is supported on
  the empty set.
* `AlgebraicGeometry.Space.hasNoSectionsSupportedIn_pushforwardModules` and
  `AlgebraicGeometry.Space.hasNoSectionsSupportedIn_modulePushforward`: a direct image along a
  morphism whose image does not meet `T` has no nonzero sections supported on `T`.
* `CategoryTheory.Abelian.mono_cokernel_desc_of_isLimit_kernelFork`: in an abelian category, if `i`
  is a kernel of `q : F ⟶ Q`, then `coker i ⟶ Q` is a monomorphism.
* `AlgebraicGeometry.Space.hasNoSectionsSupportedIn_cokernel_supportedSectionsSubmodule`: the
  quotient of `F` by its sections supported on `T` has no nonzero section supported on `T`.

## References

* [Stacks Project, Tag 0859](https://stacks.math.columbia.edu/tag/0859)
* [Stacks Project, Tag 085B](https://stacks.math.columbia.edu/tag/085B)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 03IE](https://stacks.math.columbia.edu/tag/03IE)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LV](https://stacks.math.columbia.edu/tag/03LV)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 0864](https://stacks.math.columbia.edu/tag/0864)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace CategoryTheory.Abelian

/-- The map out of the cokernel of a kernel is a monomorphism. In an abelian category, if
`i : N ⟶ F` is a kernel of `q : F ⟶ Q`, then the morphism `coker i ⟶ Q` induced by `q` is a
monomorphism. -/
@[sga "3 IV 5.2.6" "abelian case"]
theorem mono_cokernel_desc_of_isLimit_kernelFork {C : Type*} [Category C] [Abelian C]
    {N F Q : C} (i : N ⟶ F) (q : F ⟶ Q) (w : i ≫ q = 0)
    (hlim : IsLimit (KernelFork.ofι i w)) :
    Mono (cokernel.desc i q w) :=
  ((ShortComplex.mk i q w).exact_of_f_is_kernel hlim).mono_cokernelDesc

end CategoryTheory.Abelian

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-! ### Sections supported on a closed subset, from vanishing over the complement -/

/-- Let `T` be a closed subset of the points of an algebraic space `X`, `F` an `𝒪_X`-module and `s`
a section of `F` over an étale chart `W` of `X`. If `s` restricts to zero along every morphism of
charts into `W` whose points all lie over the complement of `T`, then `s` is supported on `T`. -/
theorem sectionSupportedIn_of_restrict_eq_zero_of_imageInOpen
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1)) (hT : IsClosed T)
    (F : Modules.{u, u} B S hS X.1 X.2)
    (W : SmallEtale B S hS X.1) (s : F.val.obj (op W))
    (hs : ∀ (U : SmallEtale B S hS X.1) (i : U ⟶ W),
      ImageInOpen B S hS X.1 (pointsMap B S hS _ W.1.hom ⁻¹' Tᶜ) i → F.val.map i.op s = 0) :
    SectionSupportedIn B S hS X.1 X.2 T F W s := by
  let O : TopologicalSpace.Opens
      (points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W))) :=
    ⟨pointsMap B S hS _ W.1.hom ⁻¹' Tᶜ,
      hT.isOpen_compl.preimage ((pointTopologyFamily B S hS).continuous
        (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS _) X.2 W.1.hom)⟩
  intro x hx
  by_contra hxt
  exact hx
    (largestOpenZeroLocus_maximal B S hS X.1 (moduleAddSheaf B S hS X.1 X.2 F) W s O hs hxt)

/-- Let `T` be a set of points of an algebraic space `X`, `F` an `𝒪_X`-module and `s` a section of
`F` over an étale chart `W` of `X`. If `s` is supported on `T`, then `s` restricts to zero along
every morphism of charts into `W` whose points all lie over the complement of `T`. -/
theorem restrict_eq_zero_of_sectionSupportedIn_of_imageInOpen
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1))
    (F : Modules.{u, u} B S hS X.1 X.2)
    (W : SmallEtale B S hS X.1) (s : F.val.obj (op W))
    (hs : SectionSupportedIn B S hS X.1 X.2 T F W s)
    (U : SmallEtale B S hS X.1) (i : U ⟶ W)
    (hi : ImageInOpen B S hS X.1 (pointsMap B S hS _ W.1.hom ⁻¹' Tᶜ) i) :
    F.val.map i.op s = 0 :=
  (largestOpenZeroLocus_restrict_iff B S hS X.1 (moduleAddSheaf B S hS X.1 X.2 F) W s U i).2
    fun x ↦ by
      by_contra hx
      exact hi x (hs hx)

/-- A morphism of étale charts `i : U ⟶ W` whose points all lie over the complement of `T` has a
source whose points all lie over the complement of `T`. -/
theorem range_pointsMap_subset_compl_of_imageInOpen
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1)) {U W : SmallEtale B S hS X.1}
    (i : U ⟶ W) (hi : ImageInOpen B S hS X.1 (pointsMap B S hS _ W.1.hom ⁻¹' Tᶜ) i) :
    Set.range (pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.1.hom) ⊆ Tᶜ := by
  rintro y ⟨z, rfl⟩
  have hw : yoneda.map i.hom.left ≫ W.1.hom = U.1.hom := CostructuredArrow.w i.hom
  have hz := hi z
  rw [← hw, pointsMap_comp]
  exact hz

/-- A section that restricts to zero along `m` restricts to zero along every `i = e ≫ m`. -/
theorem map_op_eq_zero_of_comp_eq
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : AlgebraicSpaces B S hS} (F : Modules.{u, u} B S hS X.1 X.2)
    {U W W' : SmallEtale B S hS X.1} {i : U ⟶ W} {e : U ⟶ W'} {m : W' ⟶ W} (he : e ≫ m = i)
    {s : F.val.obj (op W)} (h0 : F.val.map m.op s = 0) : F.val.map i.op s = 0 :=
  (F.val.congr_map_apply ((congrArg Quiver.Hom.op he.symm).trans op_comp) s).trans
    ((F.val.map_comp_apply m.op e.op s).trans
      ((congrArg (fun y ↦ F.val.map e.op y) h0).trans (map_zero _)))

/-! ### Charts factoring through an étale subspace -/

section Factorisation

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {V X : AlgebraicSpaces B S hS}

/-- Let `j : V ⟶ X` be an étale morphism of algebraic spaces with `j.hom` a monomorphism, let
`i : U ⟶ W` be a morphism of étale charts of `X` and suppose the structure morphism of `U` factors
as `g ≫ j.hom`. Then `i` factors through the composite of an étale chart `U'` of `V` with `j`. -/
theorem exists_factorisation_smallEtalePostcomp (j : V ⟶ X) (hj : IsEtale B S hS j.hom)
    [Mono j.hom] {W U : SmallEtale B S hS X.1} (i : U ⟶ W)
    (g : yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U) ⟶ V.1)
    (hg : g ≫ j.hom = U.1.hom) :
    ∃ (U' : SmallEtale B S hS V.1)
      (m : (smallEtalePostcomp B S hS j hj).obj U' ⟶ W)
      (e : U ⟶ (smallEtalePostcomp B S hS j hj).obj U'), e ≫ m = i := by
  have hcomp : IsEtale B S hS (g ≫ j.hom) := by
    rw [hg]
    exact isEtale_of_presheaf_etale B S hS U.property
  have hgE : IsEtale B S hS g := isEtale_of_comp_mono B S hS g j.hom hcomp
  let U' : SmallEtale B S hS V.1 :=
    ⟨CostructuredArrow.mk g, presheaf_etale_of_isEtale B S hS hgE⟩
  have hhom : ((smallEtalePostcomp B S hS j hj).obj U').1.hom = U.1.hom := hg
  have hwe : yoneda.map (𝟙 ((SmallEtale.toOver B S hS X.1).obj U)) ≫
      ((smallEtalePostcomp B S hS j hj).obj U').1.hom = U.1.hom := by
    rw [CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans hhom
  refine ⟨U', ObjectProperty.homMk (CostructuredArrow.homMk i.hom.left
      ((CostructuredArrow.w i.hom).trans hhom.symm)),
    ObjectProperty.homMk (CostructuredArrow.homMk (𝟙 _) hwe), ?_⟩
  apply ObjectProperty.hom_ext
  apply CostructuredArrow.ext
  exact Category.id_comp _

end Factorisation

/-! ### The kernel of the unit of étale restriction -/

/-- Let `T` be a closed set of points of an algebraic space `X` and `j : V ⟶ X` an étale morphism of
algebraic spaces with `j.hom` a monomorphism, through which every morphism from a representable
presheaf into `X` with all points outside `T` factors. For an `𝒪_X`-module `F`, a local section
killed by the unit `F ⟶ j_*(F|_V)` (Stacks 03LU) is supported on `T`. -/
theorem kernelSectionsSupportedIn_etaleModulePullbackAdjunction_unit
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {V X : AlgebraicSpaces B S hS} (j : V ⟶ X) (hj : IsEtale B S hS j.hom) [Mono j.hom]
    (T : Set (points B S hS X.1)) (hT : IsClosed T)
    (hfac : ∀ (A : BigFppfOver B S hS) (f : yoneda.obj A ⟶ X.1),
      Set.range (pointsMap B S hS (yoneda.obj A) f) ⊆ Tᶜ → ∃ g, g ≫ j.hom = f)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    KernelSectionsSupportedIn B S hS X T
      ((etaleModulePullbackAdjunction B S hS j hj).unit.app F) := by
  intro W s hs
  refine sectionSupportedIn_of_restrict_eq_zero_of_imageInOpen B S hS X T hT F W s
    fun U i hi ↦ ?_
  obtain ⟨g, hg⟩ := hfac ((SmallEtale.toOver B S hS X.1).obj U) U.1.hom
    (range_pointsMap_subset_compl_of_imageInOpen B S hS X T i hi)
  obtain ⟨U', m, e, he⟩ := exists_factorisation_smallEtalePostcomp B S hS j hj i g hg
  exact map_op_eq_zero_of_comp_eq B S hS F he
    (restrict_eq_zero_of_etaleModulePullbackAdjunction_unit_eq_zero j hj F W s hs U' m)

/-! ### Direct images along a morphism missing the subset -/

/-- A module with no sections supported on `A` has zero supported-sections inclusion. -/
private theorem supportedSectionsSubmodule_ι_eq_zero_aux
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (Y : AlgebraicSpaces B S hS) (A : Set (points B S hS Y.1))
    (G : Modules.{u, u} B S hS Y.1 Y.2) (hG : HasNoSectionsSupportedIn B S hS Y A G) :
    (supportedSectionsSubmodule B S hS Y.1 Y.2 A G).ι = 0 := by
  ext U x
  exact hG U.unop x.1 ((mem_supportedSectionsSubmodule_iff B S hS Y.1 Y.2 A G U.unop x.1).mp x.2)

/-- The inclusion of the submodule of sections supported on the empty set of points is zero. -/
theorem supportedSectionsSubmodule_ι_eq_zero
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (Y : AlgebraicSpaces B S hS) (A : Set (points B S hS Y.1)) (hA : A = ∅)
    (G : Modules.{u, u} B S hS Y.1 Y.2) :
    (supportedSectionsSubmodule B S hS Y.1 Y.2 A G).ι = 0 :=
  supportedSectionsSubmodule_ι_eq_zero_aux B S hS Y A G fun U x hx ↦
    eq_zero_of_supportOfSection_eq_empty (F := moduleAddSheaf B S hS Y.1 Y.2 G) U x
      (Set.subset_empty_iff.1 (hx.trans (by simp [hA])))

/-- A module whose supported-section submodule (Stacks 0859) has only the zero section over every
chart has no sections supported on `T`. -/
theorem hasNoSectionsSupportedIn_of_range_subset_zero
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : AlgebraicSpaces B S hS} (T : Set (points B S hS X.1))
    (M : Modules.{u, u} B S hS X.1 X.2)
    (h : ∀ W : SmallEtale B S hS X.1,
      Set.range (((supportedSectionsSubmodule B S hS X.1 X.2 T M).ι).val.app (op W)) ⊆ {0}) :
    HasNoSectionsSupportedIn B S hS X T M := fun W s hs ↦
  h W ⟨⟨s, (mem_supportedSectionsSubmodule_iff B S hS X.1 X.2 T M W s).mpr hs⟩, rfl⟩

/-- The image of the zero morphism of `𝒪`-modules on the sections over a chart is zero. -/
theorem range_val_app_zero_subset
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Y : AlgebraicSpaces B S hS} (M N : Modules.{u, u} B S hS Y.1 Y.2)
    (W : (SmallEtale B S hS Y.1)ᵒᵖ) :
    Set.range ((0 : M ⟶ N).val.app W) ⊆ {0} := by
  rintro y ⟨t, rfl⟩
  rfl

/-- A direct image along `j` has no sections supported on a closed `T` as soon as the inclusion of
the submodule of sections supported over `|j|⁻¹T` is the zero morphism. -/
theorem hasNoSectionsSupportedIn_pushforwardModules_of_ι_eq_zero
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {V X : AlgebraicSpaces B S hS} (j : V ⟶ X)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (G : Modules.{u, u} B S hS V.1 V.2)
    (hι :
      (supportedSectionsSubmodule B S hS V.1 V.2 (pointsMap B S hS V.1 j.hom ⁻¹' T) G).ι = 0) :
    HasNoSectionsSupportedIn B S hS X T
      (((smallEtaleRingedToposHom B S hS j).pushforwardModules).obj G) := by
  have hadd : ((smallEtaleRingedToposHom B S hS j).pushforwardModules).Additive :=
    pushforwardModules_eq_modulePushforward B S hS j ▸
      (inferInstance : (modulePushforward B S hS j).Additive)
  have hmap := (congrArg (smallEtaleRingedToposHom B S hS j).pushforwardModules.map hι).trans
    (Functor.map_zero _ _ _)
  refine hasNoSectionsSupportedIn_of_range_subset_zero B S hS T _ fun W ↦ ?_
  rw [← pushforward_supportedSectionsSubmodule_range_eq B S hS j T hT G W]
  exact Set.Subset.trans
    (congrArg (fun φ ↦ Set.range (SheafOfModules.Hom.val φ |>.app (op W))) hmap).subset
    (range_val_app_zero_subset B S hS _ _ _)

/-- Let `T` be a closed set of points of an algebraic space `X`, let `j : V ⟶ X` be a morphism of
algebraic spaces with `|j|⁻¹T = ∅` and let `G` be an `𝒪_V`-module. Then `j_*G` has no nonzero local
section supported on `T`. -/
theorem hasNoSectionsSupportedIn_pushforwardModules
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {V X : AlgebraicSpaces B S hS} (j : V ⟶ X)
    (T : Set (points B S hS X.1)) (hT : IsClosed T)
    (hempty : pointsMap B S hS V.1 j.hom ⁻¹' T = ∅)
    (G : Modules.{u, u} B S hS V.1 V.2) :
    HasNoSectionsSupportedIn B S hS X T
      (((smallEtaleRingedToposHom B S hS j).pushforwardModules).obj G) :=
  hasNoSectionsSupportedIn_pushforwardModules_of_ι_eq_zero B S hS j T hT G
    (supportedSectionsSubmodule_ι_eq_zero B S hS V _ hempty G)

/-- Let `T` be a closed set of points of an algebraic space `X`, let `j : V ⟶ X` be a morphism of
algebraic spaces with `|j|⁻¹T = ∅` and let `G` be an `𝒪_V`-module. Then the direct image `j_*G` of
Stacks 03LU has no nonzero local section supported on `T`. -/
theorem hasNoSectionsSupportedIn_modulePushforward
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {V X : AlgebraicSpaces B S hS} (j : V ⟶ X)
    (T : Set (points B S hS X.1)) (hT : IsClosed T)
    (hempty : pointsMap B S hS V.1 j.hom ⁻¹' T = ∅)
    (G : Modules.{u, u} B S hS V.1 V.2) :
    HasNoSectionsSupportedIn B S hS X T ((modulePushforward B S hS j).obj G) :=
  pushforwardModules_eq_modulePushforward B S hS j ▸
    hasNoSectionsSupportedIn_pushforwardModules B S hS j T hT hempty G

/-! ### The quotient by the supported sections -/

/-- The complement of a closed set `T` of points of an algebraic space `X` is the image of an étale
monomorphism `j : V ⟶ X` of algebraic spaces, through which every morphism from a representable
presheaf into `X` with all points outside `T` factors. -/
theorem exists_isEtale_mono_range_eq_compl
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1)) (hT : IsClosed T) :
    ∃ (V : AlgebraicSpaces B S hS) (j : V ⟶ X), IsEtale B S hS j.hom ∧ Mono j.hom ∧
      Set.range (pointsMap B S hS V.1 j.hom) = Tᶜ ∧
      ∀ (A : BigFppfOver B S hS) (f : yoneda.obj A ⟶ X.1),
        Set.range (pointsMap B S hS (yoneda.obj A) f) ⊆ Tᶜ → ∃ g, g ≫ j.hom = f := by
  have hopen : IsOpenSubspace B S hS (openSubspaceOfPoints B S hS X.1 Tᶜ) :=
    isOpenSubspace_openSubspaceOfPoints B S hS X.2 Tᶜ hT.isOpen_compl
  have hrange : Set.range (pointsMap B S hS _ (openSubspaceOfPoints B S hS X.1 Tᶜ).ι) = Tᶜ :=
    range_pointsMap_ι_openSubspaceOfPoints B S hS Tᶜ
  exact ⟨⟨_, hopen.1⟩, ObjectProperty.homMk (openSubspaceOfPoints B S hS X.1 Tᶜ).ι,
    isEtale_ι_of_isOpenSubspace hopen, mono_of_presheaf_isOpenImmersion hopen.2, hrange,
    fun A f hf ↦ (factorsThrough_openSubspace_iff_points B S hS X.2
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS A) _ hopen f).2 (hrange.symm ▸ hf)⟩

/-- Let `T` be a closed set of points of an algebraic space `X` and let `F` be an `𝒪_X`-module. Then
the quotient `F/Γ_T(F)` of `F` by its sections supported on `T` has no nonzero local section
supported on `T`. -/
theorem hasNoSectionsSupportedIn_cokernel_supportedSectionsSubmodule
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1)) (hT : IsClosed T)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    HasNoSectionsSupportedIn B S hS X T
      (cokernel (supportedSectionsSubmodule B S hS X.1 X.2 T F).ι) := by
  obtain ⟨V, j, hj, _, hrange, hfac⟩ := exists_isEtale_mono_range_eq_compl B S hS X T hT
  have hempty : pointsMap B S hS V.1 j.hom ⁻¹' T = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy ↦ (hrange ▸ Set.mem_range_self y : _ ∈ Tᶜ) hy
  have hQ : HasNoSectionsSupportedIn B S hS X T
      ((modulePushforward B S hS j).obj ((etaleModulePullback B S hS j hj).obj F)) :=
    hasNoSectionsSupportedIn_modulePushforward B S hS j T hT hempty _
  have hq : KernelSectionsSupportedIn B S hS X T
      ((etaleModulePullbackAdjunction B S hS j hj).unit.app F) :=
    kernelSectionsSupportedIn_etaleModulePullbackAdjunction_unit B S hS j hj T hT hfac F
  have hw := supportedSectionsInclusion_comp_eq_zero T
    ((etaleModulePullbackAdjunction B S hS j hj).unit.app F) hQ
  let k := cokernel.desc (supportedSectionsSubmodule B S hS X.1 X.2 T F).ι
    ((etaleModulePullbackAdjunction B S hS j hj).unit.app F) hw
  have hmono : Mono k :=
    Abelian.mono_cokernel_desc_of_isLimit_kernelFork _ _ hw
      (isLimitKernelForkSupportedSectionsInclusion T _ hq hQ)
  have hfmono : Mono ((SheafOfModules.forget _).map k) := inferInstance
  exact hasNoSectionsSupportedIn_of_injective T k
    (fun W ↦ PresheafOfModules.injective_of_mono ((SheafOfModules.forget _).map k) (op W)) hQ

end AlgebraicGeometry.Space
