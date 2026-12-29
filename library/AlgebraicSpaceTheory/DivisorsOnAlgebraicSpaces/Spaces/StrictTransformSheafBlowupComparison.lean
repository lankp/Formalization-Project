/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformSheafBlowupComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformComparisonOffExceptional
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformIsBlowup
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModuleEssentialImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforwardRightExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModuleUnitEpi
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Preliminaries.Tags.StacksAttribute

/-!
# Stacks 0864, clause (2): the strict transform of a module is a direct image

Let `S` be a scheme, let `A` be an algebraic space over `S`, let `Z ⊆ A` be a closed subspace,
let `b : A' ⟶ A` be the blowup of `A` in `Z` and let `f : X ⟶ A` be an algebraic space over `A`.
Stacks 0864, clause (1) says that the strict transform `X'` of `X` — the closed subspace of
`X ×_A A'` of Stacks 0862, clause (2) — **is** the blowup of `X` in the inverse image `f⁻¹Z`;
that is `AlgebraicGeometry.Space.isBlowupAlong_strictTransform` of
`library/AlgebraicSpaceTheory/DivisorsOnAlgebraicSpaces/Spaces/StrictTransformIsBlowup.lean`.
Clause (2) says that for an
`𝒪_X`-module `F` the strict transform `F'` of `F` — the quotient of `pr_X^*F` by its sections
supported on the exceptional preimage, Stacks 0862, clause (1) — **is the direct image along the
closed immersion `X' ⟶ X ×_A A'` of the strict transform of `F` relative to `X' ⟶ X`.**

This file proves clause (2), with no hypothesis beyond `b` being the blowup of `A` in `Z`.

## Main results

* `AlgebraicGeometry.Space.exists_strictTransformSheafIso_modulePushforward_of_isBlowupAlong` is
  the same statement for an arbitrary `i : X'' ⟶ X ×_A A'` whose composite with the projection to
  `X` is a blowup of `X` in `f⁻¹Z`; the tagged statement is its case `i = X' ⟶ X ×_A A'`, where
  that hypothesis is clause (1).
* `AlgebraicGeometry.Space.kernelSectionsSupportedIn_of_mono_modulePullback_map`: a morphism of
  `𝒪_X`-modules whose inverse image along an étale subspace carrying every point outside a closed
  set `T` is a monomorphism kills only sections supported on `T`.  This is the form in which the
  hypothesis `hq` of `AlgebraicGeometry.Space.exists_strictTransformSheafIso` is produced by a
  geometric argument on the complement of `T`, and it generalizes
  `AlgebraicGeometry.Space.kernelSectionsSupportedIn_etaleModulePullbackAdjunction_unit`.
* `AlgebraicGeometry.Space.etaleModulePullback_supportedSectionsSubmodule_ι_eq_zero` and
  `AlgebraicGeometry.Space.isIso_modulePullback_map_cokernelπ_supportedSectionsSubmodule`: along
  an étale morphism no point of whose source lies over `T`, the sections supported on `T` restrict
  to zero, so the inverse image of the projection onto the quotient by them is invertible.
* `CategoryTheory.mono_map_of_natIso`: being a monomorphism after a functor is invariant under a
  natural isomorphism of that functor — the monomorphism companion of
  `CategoryTheory.NatIso.isIso_map_iff`.

## Implementation notes

The isomorphism is the universal property of the supported-sections quotient,
`AlgebraicGeometry.Space.exists_strictTransformSheafIso`, applied to the canonical comparison
`q : pr_X^*F ⟶ i_*F''`.  Its three hypotheses are discharged as follows.

*The comparison is an epimorphism.*  The unit `G ⟶ i_*i^*G` of Stacks 03LU at a closed immersion
is an epimorphism, by
`AlgebraicGeometry.Space.epi_modulePullbackAdjunction_unit_of_essImage_of_annihilated`
fed the essential-image clause of Stacks 08KS
(`AlgebraicGeometry.Space.essImage_modulePushforward_of_annihilatedByKerIdeal`); the quotient map
is one; and the direct image along a closed immersion preserves epimorphisms,
`AlgebraicGeometry.Space.preservesEpimorphisms_modulePushforward_of_isClosedImmersion`.  That `i`
is a closed immersion is clause (1), through
`AlgebraicGeometry.Space.isClosedImmersion_strictTransformBlowUpComparison`.

*The target has no sections supported on the exceptional preimage.*  This is
`AlgebraicGeometry.Space.hasNoSectionsSupportedIn_modulePushforward_cokernel_supportedSections`
of
`DivisorsOnAlgebraicSpaces/Spaces/StrictTransformComparisonOffExceptional.lean`.

*The comparison kills only sections supported on the exceptional preimage.*  This is the
geometric half, and it is where clause (1)'s divisor-free content enters: over the complement
`C ⊆ X ×_A A'` of the exceptional preimage the comparison `i` is an isomorphism,
`AlgebraicGeometry.Space.isIso_fromPreimage_exceptionalPreimageComplement_of_isBlowupAlong`.  So
the inverse image `C' = i^{-1}C` is an open subspace of `X''`
(`AlgebraicGeometry.Space.isOpenSubspace_preimage`) whose inclusion `σ : C' ⟶ X''` composed with
`i` is étale and a monomorphism, and through which every chart of `X ×_A A'` lying over `Cᶜ`
factors.  No point of `C'` lies over the exceptional divisor of `b''`, so the inverse image along
`σ` of the quotient map onto `F''` is invertible, and therefore so is the inverse image of the
morphism `i^*pr_X^*F ⟶ F''` that `q` is adjunct to; the triangle identity
(`CategoryTheory.Adjunction.mono_map_map_unit_comp`) turns that into `σ^*i^*q` being a
monomorphism, the comparison of inverse images along a composite
(`AlgebraicGeometry.Space.modulePullbackCompIso`) into `(σ ≫ i)^*q` being one, and
`AlgebraicGeometry.Space.kernelSectionsSupportedIn_of_mono_modulePullback_map` into the kernel
condition.

So neither the scheme case Stacks 080E, clause (2) nor the étale-local reduction through
Stacks 0863 is used; the argument runs inside the universal property of Stacks 085U, exactly as
clause (1) does.

**No quasi-coherence of `F` is assumed.**  The Stacks Project states clause (2) for a
quasi-coherent `F` and the argument uses nothing of `F`, as the scheme-level Stacks 080E,
clause (2) in `library/SchemeTheory/Divisors/Transform/InverseImageCentre.lean` already
records.

**Two elaboration measurements.**  The triangle identity and the transport of a monomorphism
along a natural isomorphism are stated for an arbitrary adjunction and an arbitrary natural
isomorphism; asked for directly at the inverse and direct images of this situation, the same
equations exceed the elaborator's budget at `whnf`.  And the canonical comparison is unfolded by
`simp only` at the start of the proof rather than left to the final `exact`: the definition is
delta-reduced there by a rewrite instead of by a defeq check inside the existential statement,
which is the difference between 43 seconds and a timeout.

## References

* [Stacks Project, Tag 0864](https://stacks.math.columbia.edu/tag/0864)
* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 0859](https://stacks.math.columbia.edu/tag/0859)
* [Stacks Project, Tag 085U](https://stacks.math.columbia.edu/tag/085U)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 080E](https://stacks.math.columbia.edu/tag/080E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace CategoryTheory

/-- **Being a monomorphism after a functor is invariant under a natural isomorphism of that
functor.**  Stated because `CategoryTheory.NatIso.isIso_map_iff` has no monomorphism companion,
and because an instance of it at a concrete pair of large functors is otherwise assembled by
hand at every use. -/
theorem mono_map_of_natIso {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (e : F ≅ G)
    {X Y : C} (φ : X ⟶ Y) (h : Mono (F.map φ)) : Mono (G.map φ) := by
  have h1 : G.map φ = (e.app X).inv ≫ F.map φ ≫ (e.app Y).hom := by
    rw [show F.map φ ≫ (e.app Y).hom = (e.app X).hom ≫ G.map φ from e.hom.naturality φ,
      Iso.inv_hom_id_assoc]
  rw [h1]
  have := h
  infer_instance

end CategoryTheory

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Supported sections against an étale morphism missing the supported set -/

/-- **Sections supported on `T` die on an étale morphism missing `T`.**  Let `σ : V ⟶ X` be an
étale morphism of algebraic spaces no point of whose source lies over a set `T` of points of
`X`.  Then the étale restriction along `σ` of the inclusion of the submodule of sections
supported on `T` is the zero morphism.

The sections of the étale restriction over a chart `U` of `V` are the sections over the
composite chart of `X`, which lies entirely over the complement of `T`; so a section supported
on `T` there has empty support and is zero by
`AlgebraicGeometry.Space.eq_zero_of_supportOfSection_eq_empty`. -/
theorem etaleModulePullback_supportedSectionsSubmodule_ι_eq_zero
    {V X : AlgebraicSpaces B S hS} (σ : V ⟶ X) (hσ : IsEtale B S hS σ.hom)
    (T : Set (points B S hS X.1))
    (hmiss : ∀ v : points B S hS V.1, pointsMap B S hS V.1 σ.hom v ∉ T)
    (M : Modules.{u, u} B S hS X.1 X.2) :
    (etaleModulePullback.{u, u} B S hS σ hσ).map
      (supportedSectionsSubmodule B S hS X.1 X.2 T M).ι = 0 := by
  ext U x
  set W : SmallEtale B S hS X.1 := (smallEtalePostcomp B S hS σ hσ).obj U.unop with hW
  have hWhom : W.1.hom = U.unop.1.hom ≫ σ.hom := rfl
  have hsupp : supportOfSection B S hS X.1 (moduleAddSheaf B S hS X.1 X.2 M) W x.1 = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
    have hmem := (mem_supportedSectionsSubmodule_iff B S hS X.1 X.2 T M W x.1).mp x.2 hy
    refine hmiss (pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS V.1).obj U.unop)) U.unop.1.hom y) ?_
    have hcomp : pointsMap B S hS
          (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)) W.1.hom y =
        pointsMap B S hS V.1 σ.hom (pointsMap B S hS
          (yoneda.obj ((SmallEtale.toOver B S hS V.1).obj U.unop)) U.unop.1.hom y) := by
      rw [hWhom]
      exact pointsMap_comp_apply B S hS U.unop.1.hom σ.hom y
    exact hcomp ▸ hmem
  exact eq_zero_of_supportOfSection_eq_empty
    (F := moduleAddSheaf B S hS X.1 X.2 M) W x.1 hsupp

/-- **The inverse image of the quotient by the sections supported on `T` is an isomorphism along
an étale morphism missing `T`.**  For `σ : V ⟶ X` étale with no point of `V` over `T`, the
inverse image along `σ` of the projection `M ⟶ M/Γ_T(M)` is invertible.

The inverse image of the inclusion of `Γ_T(M)` is zero, by
`AlgebraicGeometry.Space.etaleModulePullback_supportedSectionsSubmodule_ι_eq_zero` transported
across Stacks 03LW; and the inverse image, being a left adjoint, carries the cokernel of that
inclusion to the cokernel of zero, whose projection is invertible. -/
theorem isIso_modulePullback_map_cokernelπ_supportedSectionsSubmodule
    {V X : AlgebraicSpaces B S hS} (σ : V ⟶ X) (hσ : IsEtale B S hS σ.hom)
    (T : Set (points B S hS X.1))
    (hmiss : ∀ v : points B S hS V.1, pointsMap B S hS V.1 σ.hom v ∉ T)
    (M : Modules.{u, u} B S hS X.1 X.2) :
    IsIso ((modulePullback B S hS σ).map
      (cokernel.π (supportedSectionsSubmodule B S hS X.1 X.2 T M).ι)) := by
  have hcolim := (modulePullbackAdjunction B S hS σ).leftAdjoint_preservesColimits.{0, 0}
  have hleft := (modulePullbackAdjunction B S hS σ).isLeftAdjoint
  have hbiprod : PreservesBinaryBiproducts (modulePullback B S hS σ) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have hadd : (modulePullback B S hS σ).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  set ι := (supportedSectionsSubmodule B S hS X.1 X.2 T M).ι with hι
  have hzero : (modulePullback B S hS σ).map ι = 0 := by
    have hnat := (modulePullbackIsoEtaleModulePullback B S hS σ hσ).hom.naturality ι
    have h0 := etaleModulePullback_supportedSectionsSubmodule_ι_eq_zero B S hS σ hσ T hmiss M
    rw [hι, h0, comp_zero] at hnat
    have := (Iso.cancel_iso_hom_right _ _
      ((modulePullbackIsoEtaleModulePullback B S hS σ hσ).app M)).1
      (hnat.trans (zero_comp).symm)
    exact this
  have hπ := PreservesCokernel.π_iso_hom (modulePullback B S hS σ) ι
  have hiso : IsIso (cokernel.π ((modulePullback B S hS σ).map ι)) :=
    cokernel.π_of_zero hzero
  have : IsIso ((modulePullback B S hS σ).map (cokernel.π ι) ≫
      (PreservesCokernel.iso (modulePullback B S hS σ) ι).hom) := by
    rw [hπ]
    exact hiso
  exact IsIso.of_isIso_comp_right _
    (PreservesCokernel.iso (modulePullback B S hS σ) ι).hom

/-! ### Reading the supported-section kernel condition off an étale cover of the complement -/

/-- **A morphism whose inverse image along an étale subspace carrying every point outside `T`
is a monomorphism kills only sections supported on `T`**, for `T` closed.

This is the shape in which `AlgebraicGeometry.Space.KernelSectionsSupportedIn` is produced by a
geometric argument on the complement of `T`: the hypothesis is about the inverse image of
Stacks 03LU along `j`, which by Stacks 03LW is étale restriction, so a monomorphism there is an
injection on the sections over every chart of `X` coming from a chart of `V`.  A subchart of `W`
all of whose points lie over `Tᶜ` factors through `V` by hypothesis, hence comes from a chart of
`V` by `AlgebraicGeometry.Space.exists_factorisation_smallEtalePostcomp`, so a section killed by
the morphism dies on it; and a section dying on every such subchart is supported on `T` by
`AlgebraicGeometry.Space.sectionSupportedIn_of_restrict_eq_zero_of_imageInOpen`.

It generalizes
`AlgebraicGeometry.Space.kernelSectionsSupportedIn_etaleModulePullbackAdjunction_unit`,
whose morphism is the unit of the restriction adjunction along `j`: there the inverse image of
the unit is a split monomorphism, by the triangle identity. -/
theorem kernelSectionsSupportedIn_of_mono_modulePullback_map
    {V X : AlgebraicSpaces B S hS} (j : V ⟶ X) (hj : IsEtale B S hS j.hom) [Mono j.hom]
    (T : Set (points B S hS X.1)) (hT : IsClosed T)
    (hfac : ∀ (a : BigFppfOver B S hS) (φ : yoneda.obj a ⟶ X.1),
      Set.range (pointsMap B S hS (yoneda.obj a) φ) ⊆ Tᶜ → ∃ ψ, ψ ≫ j.hom = φ)
    {F Q : Modules.{u, u} B S hS X.1 X.2} (φ : F ⟶ Q)
    (hmono : Mono ((modulePullback B S hS j).map φ)) :
    KernelSectionsSupportedIn B S hS X T φ := by
  -- The étale restriction of `φ` is a monomorphism, by Stacks 03LW.
  have hmono' : Mono ((etaleModulePullback.{u, u} B S hS j hj).map φ) :=
    mono_map_of_natIso (modulePullbackIsoEtaleModulePullback B S hS j hj) φ hmono
  have hinj : ∀ U : SmallEtale B S hS V.1,
      Function.Injective (φ.val.app (op ((smallEtalePostcomp B S hS j hj).obj U))) := by
    intro U
    have := hmono'
    exact PresheafOfModules.injective_of_mono
      ((SheafOfModules.forget _).map ((etaleModulePullback.{u, u} B S hS j hj).map φ)) (op U)
  intro W s hs
  refine sectionSupportedIn_of_restrict_eq_zero_of_imageInOpen B S hS X T hT F W s
    fun U i hi => ?_
  have hrange : Set.range (pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.1.hom) ⊆ Tᶜ := by
    rintro y ⟨z, rfl⟩
    have hw : yoneda.map i.hom.left ≫ W.1.hom = U.1.hom := CostructuredArrow.w i.hom
    have hz := hi z
    rw [← hw, pointsMap_comp]
    exact hz
  obtain ⟨g, hg⟩ := hfac ((SmallEtale.toOver B S hS X.1).obj U) U.1.hom hrange
  obtain ⟨U', m, e, he⟩ := exists_factorisation_smallEtalePostcomp B S hS j hj i g hg
  have h0 : F.val.map m.op s = 0 := by
    have hz : φ.val.app (op ((smallEtalePostcomp B S hS j hj).obj U'))
        (F.val.map m.op s) = 0 :=
      (PresheafOfModules.naturality_apply φ.val m.op s).trans
        ((congrArg (fun y => Q.val.map m.op y) hs).trans (map_zero _))
    exact hinj U' (hz.trans (map_zero _).symm)
  have hop : i.op = m.op ≫ e.op := by rw [← he]; rfl
  exact (F.val.congr_map_apply hop s).trans
    ((F.val.map_comp_apply m.op e.op s).trans
      ((congrArg (fun y => F.val.map e.op y) h0).trans (map_zero _)))

end AlgebraicGeometry.Space

end
