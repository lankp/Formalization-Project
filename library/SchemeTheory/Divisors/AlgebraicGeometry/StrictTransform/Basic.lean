/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StrictTransform/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import SchemeTheory.Divisors.SupportedQuotient.Basic

/-!
# The strict transform

Let `f : X ⟶ S` and `b : S' ⟶ S` be morphisms of schemes and let `E` be a quasi-coherent ideal sheaf
on `S'`. Write `pr_X` and `pr_{S'}` for the two projections of the base change `X ×_S S'`. The
strict transform of a sheaf of `𝒪_X`-modules `F` is the quotient of `pr_X^* F` by the submodule of
sections supported on `pr_{S'}^{-1}(Supp E)`, and the strict transform of `X` itself is the closed
subscheme of `X ×_S S'` cut out by the ideal of sections of the structure sheaf supported there. In
the classical case ([Stacks, Tag 080D]) `b` is the blowup of `S` in a closed subscheme and `E` its
exceptional ideal.

## Main definitions

* `DCAG.StrictTransform.baseChange`: the base change `X ×_S S'` on which the strict transform lives
* `DCAG.StrictTransform.exceptionalPreimage`: the inverse image `pr_{S'}^{-1}(Supp E)` in `X ×_S S'`
  of the support of `E`
* `DCAG.StrictTransform.sheaf`: the strict transform of a sheaf of `𝒪_X`-modules `F`: the quotient
  of `pr_X^* F` by the submodule of sections supported on `pr_{S'}^{-1}(Supp E)`
* `DCAG.StrictTransform.ideal`: the quasi-coherent ideal of sections of `𝒪_{X ×_S S'}` supported on
  `pr_{S'}^{-1}(Supp E)`, assembled from its values on affine opens

## Main results

* `DCAG.StrictTransform.exists_iso`
* `DCAG.StrictTransform.isIso_restrictFunctor_map_π`: the quotient map onto the strict transform
  becomes an isomorphism away from `pr_{S'}^{-1}(Supp E)`
* `DCAG.StrictTransform.supportedSections_sheaf_eq_zero`: the strict transform has no nonzero local
  sections supported on `pr_{S'}^{-1}(Supp E)`
* `DCAG.StrictTransform.mono_unit_app_sheaf`: the unit of the restriction adjunction away from
  `pr_{S'}^{-1}(Supp E)` is a monomorphism on the strict transform
* `DCAG.StrictTransform.ideal_eq_ker_ι`: the defining ideal of the strict transform of `X` is the
  kernel of the inclusion of the open complement of `pr_{S'}^{-1}(Supp E)`
* `DCAG.StrictTransform.ideal_eq`
* `DCAG.StrictTransform.quasiCompact_exceptionalComplement_ι`
* `AlgebraicGeometry.Scheme.Modules.mem_supportedSectionsSubmodule_unit_compl_iff_mem_ker`: a
  section of the structure sheaf over `U` is supported in the complement of an open `V` exactly when
  it lies in the kernel of the restriction map along the open immersion `V.ι`

## References

* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 084L](https://stacks.math.columbia.edu/tag/084L)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The quotient of `F` by the sections supported in a subset which is the complement of an open `V`
has monomorphic unit for the restriction adjunction along `V`. -/
public lemma mono_unit_app_cokernel_supportedSectionsι_of_compl_eq (V : X.Opens) {Z : Set X}
    (hZ : Z = (V : Set X)ᶜ) (F : X.Modules) :
    Mono ((restrictAdjunction V.ι).unit.app (cokernel (supportedSectionsι Z F))) := by
  subst hZ
  exact mono_unit_app_cokernel_supportedSectionsι_compl V F

/-- The quotient map by the sections supported in a subset which is the complement of an open `V`
becomes an isomorphism after restriction to `V`. -/
public lemma isIso_restrictFunctor_map_cokernel_π_of_compl_eq (V : X.Opens) {Z : Set X}
    (hZ : Z = (V : Set X)ᶜ) (F : X.Modules) :
    IsIso ((restrictFunctor V.ι).map (cokernel.π (supportedSectionsι Z F))) := by
  subst hZ
  exact isIso_restrictFunctor_map_cokernel_π V F

/-- The quotient of `F` by the sections supported in a subset which is the complement of an open `V`
has no nonzero local sections supported in that subset. -/
public lemma supportedSections_cokernel_eq_zero_of_compl_eq (V : X.Opens) {Z : Set X}
    (hZ : Z = (V : Set X)ᶜ) (F : X.Modules) (U : X.Opens)
    (s : Γ(cokernel (supportedSectionsι Z F), U))
    (hs : s ∈ (supportedSectionsSubmodule Z
      (cokernel (supportedSectionsι Z F))).toSubmodule.obj (op U)) :
    s = 0 := by
  subst hZ
  exact supportedSections_compl_cokernel_eq_zero V F U s hs

/-- The universal property of the quotient by the sections supported in a subset which is the
complement of an open `V`. -/
public lemma exists_cokernelSupportedSectionsIso_of_compl_eq (V : X.Opens) {Z : Set X}
    (hZ : Z = (V : Set X)ᶜ) {F Q : X.Modules} (q : F ⟶ Q) [Epi q]
    [Mono ((restrictAdjunction V.ι).unit.app Q)] [Mono ((restrictFunctor V.ι).map q)] :
    ∃ e : cokernel (supportedSectionsι Z F) ≅ Q,
      cokernel.π (supportedSectionsι Z F) ≫ e.hom = q := by
  subst hZ
  exact exists_cokernelSupportedSectionsIso V q

/-- A section of the structure sheaf over `U` is supported in the complement of an open `V`
exactly when it lies in the kernel of the restriction map along the open immersion `V.ι`. -/
public lemma mem_supportedSectionsSubmodule_unit_compl_iff_mem_ker (V : X.Opens) (U : X.Opens)
    (s : Γ(X, U)) :
    s ∈ (supportedSectionsSubmodule (V : Set X)ᶜ
        (SheafOfModules.unit X.ringCatSheaf)).toSubmodule.obj (op U) ↔
      s ∈ RingHom.ker (V.ι.app U).hom := by
  have hQ : V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = U ⊓ V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
  have hmove (W : X.Opens) (i : W ≤ U) (hW : W = U ⊓ V) :
      (X.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op s = 0) ↔
        X.presheaf.map (homOfLE i).op s = 0 := by
    subst hW
    rfl
  have hcomp : (V.ι.appIso (V.ι ⁻¹ᵁ U)).inv.hom ((V.ι.app U).hom s) =
      X.presheaf.map (homOfLE (V.ι.image_preimage_le U)).op s := by
    rw [← CommRingCat.comp_apply]
    exact congrArg (fun φ : Γ(X, U) ⟶ Γ(X, V.ι ''ᵁ (V.ι ⁻¹ᵁ U)) ↦ φ.hom s)
      (Scheme.Hom.app_appIso_inv V.ι U)
  have hker : s ∈ RingHom.ker (V.ι.app U).hom ↔
      X.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op s = 0 := by
    rw [RingHom.mem_ker, hmove _ (V.ι.image_preimage_le U) hQ]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← hcomp, h, map_zero]
    · exact (ConcreteCategory.bijective_of_isIso (V.ι.appIso (V.ι ⁻¹ᵁ U)).inv).1
        (by rw [hcomp, h, map_zero])
  exact (mem_supportedSectionsSubmodule_compl_iff_restrict_eq_zero V
    (SheafOfModules.unit X.ringCatSheaf) U s).trans hker.symm

/-- A section of the structure sheaf over `U` is supported in a subset which is the complement of an
open `V` exactly when it lies in the kernel of the restriction map along `V.ι`. -/
public lemma mem_supportedSectionsSubmodule_unit_iff_mem_ker_of_compl_eq (V : X.Opens)
    {Z : Set X} (hZ : Z = (V : Set X)ᶜ) (U : X.Opens) (s : Γ(X, U)) :
    s ∈ (supportedSectionsSubmodule Z
        (SheafOfModules.unit X.ringCatSheaf)).toSubmodule.obj (op U) ↔
      s ∈ RingHom.ker (V.ι.app U).hom := by
  subst hZ
  exact mem_supportedSectionsSubmodule_unit_compl_iff_mem_ker V U s

end AlgebraicGeometry.Scheme.Modules

namespace DCAG.StrictTransform

open AlgebraicGeometry.Scheme.Modules hiding pullback

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (b : S' ⟶ S) (E : S'.IdealSheafData)

/-- The base change `X ×_S S'` on which the strict transform lives. -/
public abbrev baseChange : Scheme.{u} :=
  Limits.pullback f b

/-- The inverse image `pr_{S'}^{-1}(Supp E)` in `X ×_S S'` of the support of `E`. -/
public abbrev exceptionalPreimage : Set (baseChange f b) :=
  (pullback.snd f b).base ⁻¹' E.support

/-- The open complement of `DCAG.StrictTransform.exceptionalPreimage`: the part of the base
change over which the strict transform changes nothing. -/
public abbrev exceptionalComplement : (baseChange f b).Opens :=
  pullback.snd f b ⁻¹ᵁ E.support.compl

/-- The inverse image `pr_{S'}^{-1}(Supp E)` is the complement of
`DCAG.StrictTransform.exceptionalComplement`. -/
public lemma exceptionalPreimage_eq_compl :
    exceptionalPreimage f b E = ((exceptionalComplement f b E : Set (baseChange f b)))ᶜ := by
  ext x
  simp

/-- If the complement of `Supp E` has quasi-compact inclusion into `S'`, then so does the complement
of `pr_{S'}^{-1}(Supp E)` in the base change. -/
public instance quasiCompact_exceptionalComplement_ι
    [QuasiCompact (Scheme.Opens.ι E.support.compl)] :
    QuasiCompact (exceptionalComplement f b E).ι := by
  have : QuasiCompact
      (pullback.fst (pullback.snd f b) (Scheme.Opens.ι E.support.compl)) :=
    quasiCompact_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (pullback.snd f b)
        (Scheme.Opens.ι E.support.compl)).flip inferInstance
  rw [← pullbackRestrictIsoRestrict_inv_fst (pullback.snd f b) E.support.compl]
  infer_instance

/-- The strict transform of a sheaf of `𝒪_X`-modules `F`: the quotient of `pr_X^* F` by the
submodule of sections supported on `pr_{S'}^{-1}(Supp E)` ([Stacks, Tag 080D (1)]). -/
@[stacks 080D "strict transform of a module"]
public abbrev sheaf (F : X.Modules) : (baseChange f b).Modules :=
  cokernel (supportedSectionsι (exceptionalPreimage f b E)
    ((Scheme.Modules.pullback (pullback.fst f b)).obj F))

/-- The quotient map onto the strict transform. -/
public abbrev π (F : X.Modules) :
    (Scheme.Modules.pullback (pullback.fst f b)).obj F ⟶ sheaf f b E F :=
  cokernel.π _

/-- The quotient map onto the strict transform becomes an isomorphism away from
`pr_{S'}^{-1}(Supp E)`. -/
public lemma isIso_restrictFunctor_map_π (F : X.Modules) :
    IsIso ((restrictFunctor (exceptionalComplement f b E).ι).map (π f b E F)) :=
  isIso_restrictFunctor_map_cokernel_π_of_compl_eq _ (exceptionalPreimage_eq_compl f b E) _

/-- The strict transform has no nonzero local sections supported on `pr_{S'}^{-1}(Supp E)`. -/
public lemma supportedSections_sheaf_eq_zero (F : X.Modules) (U : (baseChange f b).Opens)
    (s : Γ(sheaf f b E F, U))
    (hs : s ∈ (supportedSectionsSubmodule (exceptionalPreimage f b E)
      (sheaf f b E F)).toSubmodule.obj (op U)) : s = 0 :=
  supportedSections_cokernel_eq_zero_of_compl_eq _ (exceptionalPreimage_eq_compl f b E) _ U s hs

/-- The unit of the restriction adjunction away from `pr_{S'}^{-1}(Supp E)` is a monomorphism on
the strict transform. -/
public lemma mono_unit_app_sheaf (F : X.Modules) :
    Mono ((restrictAdjunction (exceptionalComplement f b E).ι).unit.app (sheaf f b E F)) :=
  mono_unit_app_cokernel_supportedSectionsι_of_compl_eq _ (exceptionalPreimage_eq_compl f b E) _

/-- An epimorphism out of `pr_X^* F` which becomes an isomorphism away from `pr_{S'}^{-1}(Supp E)`
and whose target has no sections supported there is the quotient map onto the strict transform,
compatibly. -/
public lemma exists_iso (F : X.Modules) {Q : (baseChange f b).Modules}
    (q : (Scheme.Modules.pullback (pullback.fst f b)).obj F ⟶ Q) [Epi q]
    [Mono ((restrictAdjunction (exceptionalComplement f b E).ι).unit.app Q)]
    [Mono ((restrictFunctor (exceptionalComplement f b E).ι).map q)] :
    ∃ e : sheaf f b E F ≅ Q, π f b E F ≫ e.hom = q :=
  exists_cokernelSupportedSectionsIso_of_compl_eq _ (exceptionalPreimage_eq_compl f b E) q

/-- The quasi-coherent ideal of sections of `𝒪_{X ×_S S'}` supported on
`pr_{S'}^{-1}(Supp E)`, assembled from its values on affine opens. -/
@[stacks 080D "ideal of the strict transform of a scheme"]
public def ideal : (baseChange f b).IdealSheafData :=
  Scheme.IdealSheafData.ofIdeals fun U ↦
    (supportedSectionsSubmodule (exceptionalPreimage f b E)
      (SheafOfModules.unit (baseChange f b).ringCatSheaf)).toSubmodule.obj (op U.1)

/-- The strict transform of `X`: the closed subscheme of `X ×_S S'` cut out by the ideal of sections
supported on `pr_{S'}^{-1}(Supp E)` ([Stacks, Tag 080D (2)]). -/
@[stacks 080D "strict transform of a scheme", sga "7 X 2.4" "more general"]
public abbrev scheme : Scheme.{u} :=
  (ideal f b E).subscheme

/-- The sections of the structure sheaf over `U` supported on `pr_{S'}^{-1}(Supp E)` form the
kernel of restriction to the open complement. -/
private theorem supportedSections_unit_eq_ker (U : (baseChange f b).Opens) :
    (supportedSectionsSubmodule (exceptionalPreimage f b E)
        (SheafOfModules.unit (baseChange f b).ringCatSheaf)).toSubmodule.obj (op U) =
      RingHom.ker ((exceptionalComplement f b E).ι.app U).hom :=
  Ideal.ext fun s ↦ mem_supportedSectionsSubmodule_unit_iff_mem_ker_of_compl_eq _
    (exceptionalPreimage_eq_compl f b E) U s

/-- The defining ideal of the strict transform of `X` is the kernel of the inclusion of the open
complement of `pr_{S'}^{-1}(Supp E)`. -/
@[sga "7 X 2.4" "more general"]
public lemma ideal_eq_ker_ι : ideal f b E = (exceptionalComplement f b E).ι.ker := by
  dsimp only [ideal, Scheme.Hom.ker]
  exact congrArg Scheme.IdealSheafData.ofIdeals
    (funext fun U ↦ supportedSections_unit_eq_ker f b E U.1)

/-- On an affine open the defining ideal of the strict transform of `X` consists precisely of the
sections supported on `pr_{S'}^{-1}(Supp E)`: nothing is lost in assembling the ideal from its
affine-local values. -/
public theorem ideal_eq [QuasiCompact (exceptionalComplement f b E).ι]
    (U : (baseChange f b).affineOpens) :
    (ideal f b E).ideal U =
      (supportedSectionsSubmodule (exceptionalPreimage f b E)
        (SheafOfModules.unit (baseChange f b).ringCatSheaf)).toSubmodule.obj (op U.1) := by
  rw [ideal_eq_ker_ι, Scheme.Hom.ker_apply]
  exact (supportedSections_unit_eq_ker f b E U.1).symm

end DCAG.StrictTransform

end
