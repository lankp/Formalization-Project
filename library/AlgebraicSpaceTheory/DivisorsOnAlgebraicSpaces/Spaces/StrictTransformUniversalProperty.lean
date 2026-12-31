/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformUniversalProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowup
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformProperties
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedGlobalSections
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# The quotient of a module by its sections supported on a subset

Let `X` be an algebraic space, `T` a set of points of `X` and `F` a module on `X`.  The quotient of
`F` by its sections supported on `T` is determined by two properties: the projection kills only
sections supported on `T`, and the quotient has no nonzero section supported on `T`.  The strict
transform of a module is such a quotient.

## Main definitions

* `AlgebraicGeometry.Space.HasNoSectionsSupportedIn`: a module has no nonzero section supported on
  `T`.
* `AlgebraicGeometry.Space.KernelSectionsSupportedIn`: a morphism kills only sections supported on
  `T`.

## Main results

* `AlgebraicGeometry.Space.exists_supportedQuotientIso`: an epimorphism with the two properties is
  the projection onto the quotient.
* `AlgebraicGeometry.Space.exists_strictTransformSheafIso`: the same for the strict transform of a
  module.

## References

* [Stacks Project, Tag 0859](https://stacks.math.columbia.edu/tag/0859)
* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-! ### Sections supported on a subset -/

section Supported

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
    (T : Set (points B S hS F))

/-- A morphism maps sections supported on `T` to sections supported on `T`. -/
theorem sectionSupportedIn_map {G H : Modules.{u, u} B S hS F hF} (φ : G ⟶ H)
    (W : SmallEtale B S hS F) (s : G.val.obj (op W))
    (hs : SectionSupportedIn B S hS F hF T G W s) :
    SectionSupportedIn B S hS F hF T H W (φ.val.app (op W) s) :=
  fun _ hx ↦ hs (supportOfSection_map_subset B S hS F
    ((SheafOfModules.toSheaf _).map φ) W s hx)

/-- If a morphism is injective on sections, then a section is supported on `T` as soon as its image
is. -/
theorem sectionSupportedIn_of_map {G H : Modules.{u, u} B S hS F hF} (φ : G ⟶ H)
    (hinj : ∀ V : SmallEtale B S hS F, Function.Injective (φ.val.app (op V)))
    (W : SmallEtale B S hS F) (s : G.val.obj (op W))
    (h : SectionSupportedIn B S hS F hF T H W (φ.val.app (op W) s)) :
    SectionSupportedIn B S hS F hF T G W s := by
  refine fun x hx ↦ h ?_
  refine Set.compl_subset_compl.mpr ?_ hx
  rintro y ⟨V, g, hzero, z, hz⟩
  refine ⟨V, g, ?_, z, hz⟩
  exact hinj V ((PresheafOfModules.naturality_apply φ.val g.op s).trans
    (hzero.trans (map_zero _).symm))

end Supported

section Conditions

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1))

/-- The module `G` has no nonzero section supported on `T`. -/
def HasNoSectionsSupportedIn (G : Modules.{u, u} B S hS X.1 X.2) : Prop :=
  ∀ (W : SmallEtale B S hS X.1) (s : G.val.obj (op W)),
    SectionSupportedIn B S hS X.1 X.2 T G W s → s = 0

/-- The morphism `q` kills only sections supported on `T`. -/
def KernelSectionsSupportedIn {F Q : Modules.{u, u} B S hS X.1 X.2} (q : F ⟶ Q) : Prop :=
  ∀ (W : SmallEtale B S hS X.1) (s : F.val.obj (op W)),
    q.val.app (op W) s = 0 → SectionSupportedIn B S hS X.1 X.2 T F W s

end Conditions

/-! ### The universal property -/

section Universal

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : AlgebraicSpaces B S hS} (T : Set (points B S hS X.1))
    {F Q : Modules.{u, u} B S hS X.1 X.2} (q : F ⟶ Q)

/-- The first map of the short exact sequence of a submodule and its quotient is a monomorphism. -/
theorem mono_submoduleQuotientShortComplex_f (G : Modules.{u, u} B S hS X.1 X.2)
    (N : G.Submodule) : Mono (submoduleQuotientShortComplex B S hS X G N).f :=
  inferInstanceAs (Mono N.ι)

attribute [local instance] mono_submoduleQuotientShortComplex_f

/-- A section is zero in the quotient by a submodule if and only if it lies in the submodule. -/
theorem cokernelπ_val_app_eq_zero_iff_mem (G : Modules.{u, u} B S hS X.1 X.2)
    (N : G.Submodule) (W : (SmallEtale B S hS X.1)ᵒᵖ) (x : G.val.obj W) :
    (cokernel.π N.ι).val.app W x = 0 ↔ x ∈ N.toSubmodule.obj W := by
  refine (SheafOfModules.exact_val_app_of_shortExact
    (shortExact_submoduleQuotientShortComplex B S hS X G N) W x).trans
    ⟨?_, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  rintro ⟨y, rfl⟩
  exact y.property

/-- If a module has no nonzero section supported on `T`, then neither has a submodule. -/
theorem hasNoSectionsSupportedIn_of_injective (φ : F ⟶ Q)
    (hinj : ∀ W : SmallEtale B S hS X.1, Function.Injective (φ.val.app (op W)))
    (hQ : HasNoSectionsSupportedIn B S hS X T Q) :
    HasNoSectionsSupportedIn B S hS X T F := fun W s hs ↦
  hinj W ((hQ W _ (sectionSupportedIn_map T φ W s hs)).trans (map_zero _).symm)

/-- A section is zero in the quotient by the sections supported on `T` if and only if it is
supported on `T`. -/
private theorem cokernelπ_val_app_eq_zero_iff_sectionSupportedIn (W : SmallEtale B S hS X.1)
    (s : F.val.obj (op W)) :
    (cokernel.π (supportedSectionsSubmodule B S hS X.1 X.2 T F).ι).val.app (op W) s = 0 ↔
      SectionSupportedIn B S hS X.1 X.2 T F W s :=
  (cokernelπ_val_app_eq_zero_iff_mem F _ (op W) s).trans
    (mem_supportedSectionsSubmodule_iff B S hS X.1 X.2 T F W s)

/-- The projection onto the quotient by the sections supported on `T` kills only sections supported
on `T`. -/
theorem kernelSectionsSupportedIn_cokernelProjection :
    KernelSectionsSupportedIn B S hS X T
      (cokernel.π (supportedSectionsSubmodule B S hS X.1 X.2 T F).ι) := fun W s hs ↦
  (cokernelπ_val_app_eq_zero_iff_sectionSupportedIn T W s).mp hs

/-- A morphism to a module without sections supported on `T` kills every section supported on `T`.
-/
private theorem app_eq_zero_of_mem_supportedSectionsSubmodule
    (hQ : HasNoSectionsSupportedIn B S hS X T Q) (W : SmallEtale B S hS X.1)
    (s : F.val.obj (op W))
    (hs : s ∈ (supportedSectionsSubmodule B S hS X.1 X.2 T F).toSubmodule.obj (op W)) :
    q.val.app (op W) s = 0 :=
  hQ W _ (sectionSupportedIn_map T q W s
    ((mem_supportedSectionsSubmodule_iff B S hS X.1 X.2 T F W s).mp hs))

/-- A morphism to a module without sections supported on `T` is zero on the submodule of the
sections supported on `T`. -/
theorem supportedSectionsInclusion_comp_eq_zero (hQ : HasNoSectionsSupportedIn B S hS X T Q) :
    (supportedSectionsSubmodule B S hS X.1 X.2 T F).ι ≫ q = 0 := by
  ext W x
  exact app_eq_zero_of_mem_supportedSectionsSubmodule T q hQ W.unop _ x.property

/-- Let `q` kill only sections supported on `T`, and let its target have none.  A morphism `k` into
`F` satisfies `k ≫ q = 0` if and only if its composite with the projection onto the quotient of `F`
by the sections supported on `T` is zero. -/
theorem comp_cokernelProjection_eq_zero_iff (hq : KernelSectionsSupportedIn B S hS X T q)
    (hQ : HasNoSectionsSupportedIn B S hS X T Q) {A : Modules.{u, u} B S hS X.1 X.2}
    (k : A ⟶ F) :
    k ≫ cokernel.π (supportedSectionsSubmodule B S hS X.1 X.2 T F).ι = 0 ↔ k ≫ q = 0 := by
  constructor
  · intro h
    ext W a
    have hka : (cokernel.π (supportedSectionsSubmodule B S hS X.1 X.2 T F).ι).val.app W
        (k.val.app W a) = 0 :=
      congrArg (fun m : A ⟶ _ ↦ m.val.app W a) h
    exact app_eq_zero_of_mem_supportedSectionsSubmodule T q hQ W.unop _
      ((cokernelπ_val_app_eq_zero_iff_mem F _ W _).mp hka)
  · intro h
    ext W a
    have hka : q.val.app W (k.val.app W a) = 0 :=
      congrArg (fun m : A ⟶ _ ↦ m.val.app W a) h
    exact (cokernelπ_val_app_eq_zero_iff_sectionSupportedIn T W.unop _).mpr (hq W.unop _ hka)

/-- If `q` kills only sections supported on `T` and its target has none, then the submodule of the
sections supported on `T` is a kernel of `q`. -/
def isLimitKernelForkSupportedSectionsInclusion (hq : KernelSectionsSupportedIn B S hS X T q)
    (hQ : HasNoSectionsSupportedIn B S hS X T Q) :
    IsLimit (KernelFork.ofι (supportedSectionsSubmodule B S hS X.1 X.2 T F).ι
      (supportedSectionsInclusion_comp_eq_zero T q hQ)) := by
  have hses := shortExact_submoduleQuotientShortComplex B S hS X F
    (supportedSectionsSubmodule B S hS X.1 X.2 T F)
  refine KernelFork.IsLimit.ofι' _ _ fun k hk ↦
    ⟨hses.exact.lift k ((comp_cokernelProjection_eq_zero_iff T q hq hQ k).mpr hk),
      hses.exact.lift_f k _⟩

/-- Let `q : F ⟶ Q` be an epimorphism that kills only sections supported on `T`, and let `Q` have no
nonzero section supported on `T`.  Then `Q` is the quotient of `F` by its sections supported on `T`,
compatibly with the projections. -/
theorem exists_supportedQuotientIso (hqe : Epi q)
    (hq : KernelSectionsSupportedIn B S hS X T q)
    (hQ : HasNoSectionsSupportedIn B S hS X T Q) :
    ∃ e : cokernel (supportedSectionsSubmodule B S hS X.1 X.2 T F).ι ≅ Q,
      cokernel.π (supportedSectionsSubmodule B S hS X.1 X.2 T F).ι ≫ e.hom = q :=
  have := hqe
  have hc := Abelian.epiIsCokernelOfKernel _
    (isLimitKernelForkSupportedSectionsInclusion T q hq hQ)
  ⟨(cokernelIsCokernel _).coconePointUniqueUpToIso hc,
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _) hc .one⟩

end Universal

/-! ### The universal property of the strict transform of a module -/

section StrictTransform

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {A X A' : AlgebraicSpaces B S hS} (f : X ⟶ A) (b : A' ⟶ A) (E : Subfunctor A'.1)
    (F : Modules.{u, u} B S hS X.1 X.2)

/-- Let `b : A' ⟶ A` and `f : X ⟶ A` be morphisms of algebraic spaces, `E` a subspace of `A'` and
`F` a module on `X`.  Let `q` be an epimorphism from the pullback of `F` to `X ×_A A'` that kills
only sections supported on the inverse image of `E`, and let its target have no nonzero section
supported there.  Then `q` is the quotient map onto the strict transform of `F`. -/
theorem exists_strictTransformSheafIso
    {Q : Modules.{u, u} B S hS (strictTransformPullback B S hS f b).1
      (strictTransformPullback B S hS f b).2}
    (q : (modulePullback B S hS (strictTransformPullbackToSource B S hS f b)).obj F ⟶ Q)
    (hqe : Epi q)
    (hq : KernelSectionsSupportedIn B S hS (strictTransformPullback B S hS f b)
      (exceptionalPreimageSet B S hS f b E) q)
    (hQ : HasNoSectionsSupportedIn B S hS (strictTransformPullback B S hS f b)
      (exceptionalPreimageSet B S hS f b E) Q) :
    ∃ e : strictTransformSheaf B S hS f b E F ≅ Q,
      strictTransformSheafQuotient B S hS f b E F ≫ e.hom = q :=
  exists_supportedQuotientIso (exceptionalPreimageSet B S hS f b E) q hqe hq hQ

end StrictTransform

end AlgebraicGeometry.Space

end
