/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MeromorphicGenericPointDecomposition/ModuleValued.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Descent.FpqcQuasicoherent
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.ConstructionsOfSchemes.MeromorphicGenericPointDecomposition.Quasicoherent
public import SchemeTheory.Descent.QuasiCoherent.Effective
public import Preliminaries.SheavesOfModules.MeromorphicGenericPointDecomposition.Coproduct
public import SchemeTheory.Divisors.GenericPointDecomposition.Defs
public import SchemeTheory.Divisors.Meromorphic.Denominators

/-!
# The modules at the generic points

For a quasi-coherent module `F` and the generic point `η` of an irreducible component of `X`, the
module of `F` at `η` is the pushforward to `X` of the restriction of `F` to `Spec 𝒪_{X, η}`.

## Main definitions

* `AlgebraicGeometry.genericPointStalkKModule`: this module over the sheaf of meromorphic
  functions.

## Main results

* `AlgebraicGeometry.isQuasicoherent_genericPointStalkModuleOf`,
  `AlgebraicGeometry.isQuasicoherent_pi_genericPointStalkModuleOf`: these modules and their product
  are quasi-coherent.
* `AlgebraicGeometry.meromorphicSections_isQuasicoherent_of_nonempty_iso_product`: `K_X(F)` is
  quasi-coherent if it is their product.

## References

* [Stacks Project, Tag 0EMF](https://stacks.math.columbia.edu/tag/0EMF)
* [Stacks Project, Tag 02OW](https://stacks.math.columbia.edu/tag/02OW)
* [Stacks Project, Tag 0EMH](https://stacks.math.columbia.edu/tag/0EMH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.GenericPointGluing (fromSpecStalk_preimage_eq_bot)
open DCAG.AlgebraicGeometry.GenericPointDecomposition
  (genericPointStalkModuleOf meromorphicSections)

universe u

noncomputable section

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-! ### Sections over an empty open set -/

private lemma eq_zero_of_isTerminal {A : AddCommGrpCat.{u}} (h : IsTerminal A)
    (x : ToType A) : x = 0 := by
  have hid : (𝟙 A) = 0 := h.hom_ext _ _
  have h2 := ConcreteCategory.congr_hom hid x
  simp only [ConcreteCategory.id_apply] at h2
  rw [h2]
  simp

/-- A sheaf of modules on a scheme has no sections over an empty open set: the sheaf condition
for the empty covering of `⊥` makes that module of sections a terminal abelian group. -/
lemma subsingleton_sections_of_eq_bot {Y : Scheme.{u}} (N : Y.Modules) {U : Y.Opens}
    (hU : U = ⊥) : Subsingleton (ToType Γ(N, U)) := by
  have hterm : IsTerminal (((SheafOfModules.toSheaf Y.ringCatSheaf).obj N).obj.obj (op U)) :=
    TopCat.Sheaf.isTerminalOfEqEmpty _ hU
  exact ⟨fun a b ↦ (eq_zero_of_isTerminal hterm a).trans
    (eq_zero_of_isTerminal hterm b).symm⟩

/-! ### The generic-point contributions form a locally finite family -/

/-- The generic-point contribution of a module at a generic point outside an open set restricts
to a zero module on that open set: the spectrum of the local ring there does not meet the open
set, so the pullback has no sections over its preimage. -/
lemma isZero_restrict_genericPointStalkModuleOf {V : X.Opens} (F : X.Modules)
    (η : genericPoints X) (hη : (η : X) ∉ V) :
    IsZero ((Scheme.Modules.restrictFunctor V.ι).obj (genericPointStalkModuleOf X F η)) := by
  refine isZero_of_subsingleton_sections fun U ↦ ?_
  have hnot : (η : X) ∉ V.ι ''ᵁ U := fun hmem ↦ hη (V.ι_image_le U hmem)
  have hbot : X.fromSpecStalk η.1 ⁻¹ᵁ (V.ι ''ᵁ U) = ⊥ := fromSpecStalk_preimage_eq_bot η.2 hnot
  exact subsingleton_sections_of_eq_bot
    ((Scheme.Modules.pullback (X.fromSpecStalk η.1)).obj F) hbot

/-! ### Quasi-coherence of the generic-point contributions -/

/-- The generic-point contribution of a quasi-coherent module is quasi-coherent: the pullback of
a quasi-coherent module is quasi-coherent, and `j_η` is an affine morphism. -/
instance isQuasicoherent_genericPointStalkModuleOf (F : X.Modules) [F.IsQuasicoherent]
    (η : genericPoints X) : (genericPointStalkModuleOf X F η).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom
    (X.fromSpecStalk η.1) _

/-- If every quasi-compact open has finitely many irreducible components, then the product over the
generic points `η` of the `j_{η, *} j_η^* F` is quasi-coherent for `F` quasi-coherent. -/
theorem isQuasicoherent_pi_genericPointStalkModuleOf (X : Scheme.{u}) (F : X.Modules)
    [F.IsQuasicoherent]
    (hfinite : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    (∏ᶜ fun η : genericPoints X ↦ genericPointStalkModuleOf X F η).IsQuasicoherent := by
  refine DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_of_restrict_affineOpens
    (∏ᶜ fun η : genericPoints X ↦ genericPointStalkModuleOf X F η) fun V ↦ ?_
  obtain ⟨V, hV⟩ := V
  have hfin : Finite {η : genericPoints X // (η : X) ∈ V} :=
    finite_genericPoints_mem_of_isCompact X V hV.isCompact hfinite
  have h1 : (∏ᶜ fun η : genericPoints X ↦ genericPointStalkModuleOf X F η).restrict V.ι ≅
      ∏ᶜ fun η : genericPoints X ↦ (genericPointStalkModuleOf X F η).restrict V.ι :=
    restrictPiIso V.ι _
  have h2 : (∏ᶜ fun η : genericPoints X ↦ (genericPointStalkModuleOf X F η).restrict V.ι) ≅
      ∏ᶜ fun s : {η : genericPoints X // (η : X) ∈ V} ↦
        (genericPointStalkModuleOf X F s.1).restrict V.ι :=
    piSubtypeIsoOfSubsingletonHom _ (fun η : genericPoints X ↦ (η : X) ∈ V)
      fun η hη W ↦ ⟨fun f g ↦ (isZero_restrict_genericPointStalkModuleOf F η hη).eq_of_tgt f g⟩
  have h3 : (∏ᶜ fun s : {η : genericPoints X // (η : X) ∈ V} ↦
      (genericPointStalkModuleOf X F s.1).restrict V.ι).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.MeromorphicQuasicoherent.isQuasicoherent_pi _ fun s ↦
      Scheme.Modules.isQuasicoherent_restrictFunctor V.ι (genericPointStalkModuleOf X F s.1)
  exact DCAG.Descent.isQuasicoherent_of_iso (h1 ≪≫ h2).symm h3

/-! ### The comparison morphism -/

/-- The structure sheaf of the spectrum of a stalk, read in `RingCat` at the type
`Sheaf (Opens.grothendieckTopology _) RingCat` rather than through `TopCat.Sheaf`, so that it is
recognised as a sheaf of rings over which `SheafOfModules` has a category. -/
abbrev specStalkRingCatSheaf (X : Scheme.{u}) (x : X) :
    Sheaf (Opens.grothendieckTopology ((Spec (X.presheaf.stalk x)) : TopCat)) RingCat.{u} :=
  (Spec (X.presheaf.stalk x)).ringCatSheaf

/-- The comparison map `K_X ⟶ j_{η, *} 𝒪_{Spec 𝒪_{X, η}}` of sheaves of rings, read in
`RingCat` as a structure map for pushforward of sheaves of modules along `j_η`. -/
abbrev toStalkSpecPushforwardRingCatSheafHom (η : genericPoints X) :
    DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.totalQuotientSheaf
      ⟶
      ((Opens.map (X.fromSpecStalk η.1).base).sheafPushforwardContinuous RingCat.{u} _ _).obj
        (specStalkRingCatSheaf X η.1) :=
  (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat RingCat.{u})).map
    (toStalkSpecPushforwardSheaf η)

/-- The structure map of `j_η` factors through the sheaf of total quotient rings. -/
lemma toTotalQuotientRingSheaf_comp_toStalkSpecPushforwardRingCatSheafHom
    (η : genericPoints X) :
    toTotalQuotientRingSheaf X ≫ toStalkSpecPushforwardRingCatSheafHom η =
      (X.fromSpecStalk η.1).toRingCatSheafHom :=
  ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ CommRingCat RingCat.{u})).map_comp X.toTotalQuotientSheaf
        (toStalkSpecPushforwardSheaf η)).symm.trans
    (congrArg (sheafCompose (Opens.grothendieckTopology X)
      (forget₂ CommRingCat RingCat.{u})).map
        (toTotalQuotientSheaf_comp_toStalkSpecPushforwardSheaf η))

/-- The generic-point contribution `j_{η, *} j_η^* F`, read as a sheaf of modules over the sheaf
of total quotient rings: the pushforward along `j_η` taken over the ring sheaf
`j_{η, *} 𝒪_{Spec 𝒪_{X, η}}` and then restricted along `K_X ⟶ j_{η, *} 𝒪_{Spec 𝒪_{X, η}}`. -/
abbrev genericPointStalkKModule (F : X.Modules) (η : genericPoints X) :
    SheafOfModules.{u} (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
      X.totalQuotientSheaf) :=
  (SheafOfModules.pushforward (toStalkSpecPushforwardRingCatSheafHom η)).obj
    ((Scheme.Modules.pullback (X.fromSpecStalk η.1)).obj F)

/-- Restricting scalars along `𝒪_X ⟶ K_X` returns the generic-point contribution: pushforward
along `j_η` is pushforward over `j_{η, *} 𝒪_{Spec 𝒪_{X, η}}` followed by restriction of scalars,
and the two structure maps agree. -/
lemma restrictScalars_genericPointStalkKModule (F : X.Modules) (η : genericPoints X) :
    (SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).obj
        (genericPointStalkKModule F η) = genericPointStalkModuleOf X F η := by
  rw [show (SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).obj
      (genericPointStalkKModule F η) =
    (SheafOfModules.pushforward
        (toTotalQuotientRingSheaf X ≫ toStalkSpecPushforwardRingCatSheafHom η)).obj
      ((Scheme.Modules.pullback (X.fromSpecStalk η.1)).obj F) from rfl,
    toTotalQuotientRingSheaf_comp_toStalkSpecPushforwardRingCatSheafHom η]
  rfl

/-- The change-of-rings adjunction along `𝒪_X ⟶ K_X`, whose unit is
`AlgebraicGeometry.toMeromorphicSectionSheafAsModule`. -/
abbrev totalQuotientChangeOfRingsAdjunction (X : Scheme.{u}) :=
  DCAG.Sheaves.RingedToposModules.extendRestrictScalarsAdjunction
    (Opens.grothendieckTopology X) X.toTotalQuotientSheaf.hom
    (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) X.sheaf).property
    (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
      X.totalQuotientSheaf).property

/-! ### Transfer between the two decompositions -/

/-- If every quasi-compact open has finitely many irreducible components and the sheaf of
meromorphic sections of a quasi-coherent module `F` is the product of the `j_{η, *} j_η^* F`, then
it is quasi-coherent. -/
theorem meromorphicSections_isQuasicoherent_of_nonempty_iso_product (X : Scheme.{u})
    (F : X.Modules) [F.IsQuasicoherent]
    (hfinite : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (h : Nonempty (meromorphicSections X F ≅
      ∏ᶜ fun η : genericPoints X ↦ genericPointStalkModuleOf X F η)) :
    (meromorphicSections X F).IsQuasicoherent :=
  DCAG.Descent.isQuasicoherent_of_iso h.some.symm
    (isQuasicoherent_pi_genericPointStalkModuleOf X F hfinite)

end AlgebraicGeometry
