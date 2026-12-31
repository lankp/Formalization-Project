/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.GenericPointSheaf.Sections
public import SchemeTheory.MorphismsOfSchemes.Normalization.Affine
public import SchemeTheory.Divisors.GenericFunctions.Defs
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product

/-!
# The sheaf of rational functions

The sheaf of rational functions of a scheme is the product of AxiomMath's sheaves
`DCAG.AlgebraicGeometry.GenericPointSheaf.genericPointStalkModule` over the generic points of the
irreducible components: its sections over `U` are the families of elements of the local rings at the
generic points of `U`.

## Main definitions

* `AlgebraicGeometry.Scheme.genericFunctionsSheaf`: the sheaf of rational functions.
* `AlgebraicGeometry.Scheme.genericValues`: a section over `U` as a rational function, extended by
  zero to the components which do not meet `U`.

## Main results

* `AlgebraicGeometry.Scheme.existsUnique_genericValues_eq`: the sections of the sheaf of rational
  functions.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.2 (1).
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.GenericPointDecomposition DCAG.AlgebraicGeometry.GenericPointSheaf

universe u

namespace AlgebraicGeometry.Scheme

variable {W : Scheme.{u}}

variable (W) in
/-- The sheaf of rational functions of a scheme: the product, over the generic points `η` of the
irreducible components, of the direct images of the structure sheaves of the spectra of the local
rings at `η`. -/
noncomputable def genericFunctionsSheaf : W.Modules := ∏ᶜ genericPointStalkModule W

/-- AxiomMath's isomorphism between the sections over `U` of the contribution of `η` and the local
ring at `η` is the restriction to the whole spectrum of the local ring. -/
theorem genericPointStalkModuleSectionsIso_hom {η : genericPoints W} {U : W.Opens}
    (hη : η.1 ∈ U) : (genericPointStalkModuleSectionsIso hη).hom =
      (Spec (W.presheaf.stalk η.1)).presheaf.map
        (homOfLE (DCAG.AlgebraicGeometry.GenericPointGluing.fromSpecStalk_preimage_eq_top
          η.2 hη).ge).op ≫ (ΓSpecIso (W.presheaf.stalk η.1)).hom := by
  rw [genericPointStalkModuleSectionsIso, Iso.trans_hom, eqToIso.hom]
  congr 1
  exact (eqToHom_map (Spec (W.presheaf.stalk η.1)).presheaf (congrArg op
    (DCAG.AlgebraicGeometry.GenericPointGluing.fromSpecStalk_preimage_eq_top η.2 hη))).symm

/-- The value at `η` of a section over `U` of the contribution of `η`. -/
noncomputable def genericPointStalkModuleValue {η : genericPoints W} {U : W.Opens}
    (hη : η.1 ∈ U) :
    Γ(genericPointStalkModule W η, U) →+ W.presheaf.stalk η.1 :=
  (genericPointStalkModuleSectionsIso hη).hom.hom.toAddMonoidHom

theorem bijective_genericPointStalkModuleValue {η : genericPoints W} {U : W.Opens}
    (hη : η.1 ∈ U) : Function.Bijective (genericPointStalkModuleValue hη) :=
  ConcreteCategory.bijective_of_isIso (genericPointStalkModuleSectionsIso hη).hom

theorem genericPointStalkModuleValue_smul {η : genericPoints W} {U : W.Opens} (hη : η.1 ∈ U)
    (r : Γ(W, U)) (s : Γ(genericPointStalkModule W η, U)) :
    genericPointStalkModuleValue hη (r • s) =
      W.presheaf.germ U η.1 hη r * genericPointStalkModuleValue hη s := by
  have e : (W.fromSpecStalk η.1).app U ≫ (genericPointStalkModuleSectionsIso hη).hom =
      W.presheaf.germ U η.1 hη := by
    rw [genericPointStalkModuleSectionsIso_hom, fromSpecStalk_app hη, Category.assoc,
      Category.assoc, ← Functor.map_comp_assoc, ← op_comp,
      Subsingleton.elim (_ ≫ homOfLE _) (𝟙 _), op_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  refine (map_mul (genericPointStalkModuleSectionsIso hη).hom.hom
    ((W.fromSpecStalk η.1).app U r) s).trans ?_
  exact congrArg (· * genericPointStalkModuleValue hη s) (ConcreteCategory.congr_hom e r)

theorem genericPointStalkModuleValue_map {η : genericPoints W} {U V : W.Opens} (i : V ⟶ U)
    (hη : η.1 ∈ V) (s : Γ(genericPointStalkModule W η, U)) :
    genericPointStalkModuleValue hη ((genericPointStalkModule W η).presheaf.map i.op s) =
      genericPointStalkModuleValue (i.le hη) s := by
  have e : (Spec (W.presheaf.stalk η.1)).presheaf.map
      ((Opens.map (W.fromSpecStalk η.1).base).map i).op ≫
        (genericPointStalkModuleSectionsIso hη).hom =
      (genericPointStalkModuleSectionsIso (i.le hη)).hom := by
    rw [genericPointStalkModuleSectionsIso_hom, genericPointStalkModuleSectionsIso_hom,
      ← Functor.map_comp_assoc]
    rfl
  exact ConcreteCategory.congr_hom e s

open Classical in
/-- A section of the sheaf of rational functions over `U`, as a rational function of `W`: its value
at a generic point `η` is the value of the section if `η` lies in `U`, and zero if not. -/
noncomputable def genericValues (U : W.Opens) :
    Γ(W.genericFunctionsSheaf, U) →+ W.GenericFunctions :=
  AddMonoidHom.pi fun η ↦ if hη : η.1 ∈ U then
    (genericPointStalkModuleValue hη).comp
      ((Pi.π (genericPointStalkModule W) η).app U).hom else 0

theorem genericValues_apply_of_mem {U : W.Opens} (s : Γ(W.genericFunctionsSheaf, U))
    {η : genericPoints W} (hη : η.1 ∈ U) : genericValues U s η =
      genericPointStalkModuleValue hη ((Pi.π (genericPointStalkModule W) η).app U s) := by
  classical
  change (dite _ _ _ : _ →+ W.presheaf.stalk η.1) s = _
  exact DFunLike.congr_fun (dite_eq_left hη) s

theorem genericValues_apply_of_notMem {U : W.Opens} (s : Γ(W.genericFunctionsSheaf, U))
    {η : genericPoints W} (hη : η.1 ∉ U) : genericValues U s η = 0 := by
  simp [genericValues, hη]

theorem genericValues_smul {U : W.Opens} (r : Γ(W, U)) (s : Γ(W.genericFunctionsSheaf, U))
    {η : genericPoints W} (hη : η.1 ∈ U) :
    genericValues U (r • s) η = W.presheaf.germ U η.1 hη r * genericValues U s η := by
  rw [genericValues_apply_of_mem _ hη, genericValues_apply_of_mem _ hη,
    ← genericPointStalkModuleValue_smul]
  exact congrArg _ (Modules.Hom.app_smul (Pi.π (genericPointStalkModule W) η) r s)

theorem genericValues_map {U V : W.Opens} (i : V ⟶ U) (s : Γ(W.genericFunctionsSheaf, U))
    {η : genericPoints W} (hη : η.1 ∈ V) :
    genericValues V (W.genericFunctionsSheaf.presheaf.map i.op s) η = genericValues U s η := by
  rw [genericValues_apply_of_mem _ hη, genericValues_apply_of_mem _ (i.le hη),
    ← genericPointStalkModuleValue_map i hη]
  exact congrArg _ (ConcreteCategory.congr_hom
    ((Pi.π (genericPointStalkModule W) η).mapPresheaf.naturality i.op) s)

/-- **The sections over `U` of the sheaf of rational functions** are the rational functions which
are zero on the components which do not meet `U`. -/
theorem existsUnique_genericValues_eq {U : W.Opens} {f : W.GenericFunctions}
    (hf : ∀ η : genericPoints W, η.1 ∉ U → f η = 0) :
    ∃! s : Γ(W.genericFunctionsSheaf, U), genericValues U s = f := by
  classical
  have hb := DCAG.AlgebraicGeometry.MeromorphicQuasicoherent.bijective_piApp
    (genericPointStalkModule W) U
  have hv (η : genericPoints W) : ∃ t : Γ(genericPointStalkModule W η, U),
      ∀ hη : η.1 ∈ U, genericPointStalkModuleValue hη t = f η := by
    by_cases hη : η.1 ∈ U
    · exact ((bijective_genericPointStalkModuleValue hη).2 (f η)).imp fun t ht _ ↦ ht
    · exact ⟨0, fun h ↦ absurd h hη⟩
  choose t ht using hv
  obtain ⟨s, hs⟩ := hb.2 t
  refine ⟨s, funext fun η ↦ ?_, fun s' hs' ↦ hb.1 (funext fun η ↦ ?_)⟩
  · by_cases hη : η.1 ∈ U
    · rw [genericValues_apply_of_mem s hη, ← ht η hη]
      exact congrArg _ (congrFun hs η)
    · rw [genericValues_apply_of_notMem s hη, hf η hη]
  · by_cases hη : η.1 ∈ U
    · refine (bijective_genericPointStalkModuleValue hη).1 ?_
      refine (genericValues_apply_of_mem s' hη).symm.trans ?_
      rw [hs', ← ht η hη]
      exact congrArg _ (congrFun hs η).symm
    · have := subsingleton_genericPointStalkModule_sections hη
      exact Subsingleton.elim _ _

end AlgebraicGeometry.Scheme
