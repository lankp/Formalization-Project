/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocallyBijectiveUniqueness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorLocallyFree

/-!
# Morphisms of sheaves of modules and locally bijective morphisms
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace DCAG.SheafOfModules.TensorLocalProperties

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{w}} {P Q : PresheafOfModules.{w} R.obj}
  {M N : SheafOfModules.{w} R}

/-- Two morphisms of sheaves of modules that agree after a locally bijective morphism are equal. -/
theorem hom_ext_of_locallyBijective (f : P ⟶ M.val)
    [PresheafOfModules.IsLocallyInjective J f]
    [PresheafOfModules.IsLocallySurjective J f] {a b : M ⟶ N}
    (h : f ≫ a.val = f ≫ b.val) : a = b :=
  _root_.SheafOfModules.hom_ext
    ((moduleHomEquivOfLocallyBijective f N.isSheaf).injective h)

/-- `isoOfIsLocallyBijective` extends the isomorphism of the presheaves. -/
theorem isoOfIsLocallyBijective_hom (f : P ⟶ M.val) (g : Q ⟶ N.val)
    [PresheafOfModules.IsLocallyInjective J f]
    [PresheafOfModules.IsLocallySurjective J f]
    [PresheafOfModules.IsLocallyInjective J g]
    [PresheafOfModules.IsLocallySurjective J g] (e : P ≅ Q) :
    f ≫ (isoOfIsLocallyBijective f g e).hom.val = e.hom ≫ g :=
  (moduleHomEquivOfLocallyBijective f N.isSheaf).apply_symm_apply _

variable {P' Q' : PresheafOfModules.{w} R.obj} {M' N' : SheafOfModules.{w} R}

/-- `isoOfIsLocallyBijective` is natural. -/
theorem isoOfIsLocallyBijective_naturality
    (f : P ⟶ M.val) (g : Q ⟶ N.val) (f' : P' ⟶ M'.val) (g' : Q' ⟶ N'.val)
    [PresheafOfModules.IsLocallyInjective J f]
    [PresheafOfModules.IsLocallySurjective J f]
    [PresheafOfModules.IsLocallyInjective J g]
    [PresheafOfModules.IsLocallySurjective J g]
    [PresheafOfModules.IsLocallyInjective J f']
    [PresheafOfModules.IsLocallySurjective J f']
    [PresheafOfModules.IsLocallyInjective J g']
    [PresheafOfModules.IsLocallySurjective J g']
    (e : P ≅ Q) (e' : P' ≅ Q') {φ : M ⟶ M'} {ψ : N ⟶ N'} {p : P ⟶ P'} {q : Q ⟶ Q'}
    (hφ : f ≫ φ.val = p ≫ f') (hψ : g ≫ ψ.val = q ≫ g')
    (hpq : p ≫ e'.hom = e.hom ≫ q) :
    φ ≫ (isoOfIsLocallyBijective f' g' e').hom =
      (isoOfIsLocallyBijective f g e).hom ≫ ψ := by
  refine hom_ext_of_locallyBijective f ?_
  have h1 : f ≫ (φ ≫ (isoOfIsLocallyBijective f' g' e').hom).val = e.hom ≫ q ≫ g' := by
    rw [_root_.SheafOfModules.comp_val, ← Category.assoc, hφ, Category.assoc,
      isoOfIsLocallyBijective_hom, ← Category.assoc, hpq, Category.assoc]
  have h2 : f ≫ ((isoOfIsLocallyBijective f g e).hom ≫ ψ).val = e.hom ≫ q ≫ g' := by
    rw [_root_.SheafOfModules.comp_val, ← Category.assoc, isoOfIsLocallyBijective_hom,
      Category.assoc, hψ]
  exact h1.trans h2.symm

/-- `isoOfIsLocallyBijective` with explicit hypotheses. -/
noncomputable def isoOfLocallyBijective (f : P ⟶ M.val) (g : Q ⟶ N.val)
    (hfi : PresheafOfModules.IsLocallyInjective J f)
    (hfs : PresheafOfModules.IsLocallySurjective J f)
    (hgi : PresheafOfModules.IsLocallyInjective J g)
    (hgs : PresheafOfModules.IsLocallySurjective J g) (e : P ≅ Q) : M ≅ N :=
  letI := hfi
  letI := hfs
  letI := hgi
  letI := hgs
  isoOfIsLocallyBijective f g e

/-- `isoOfLocallyBijective` is natural. -/
theorem isoOfLocallyBijective_naturality
    (f : P ⟶ M.val) (g : Q ⟶ N.val) (f' : P' ⟶ M'.val) (g' : Q' ⟶ N'.val)
    (hfi : PresheafOfModules.IsLocallyInjective J f)
    (hfs : PresheafOfModules.IsLocallySurjective J f)
    (hgi : PresheafOfModules.IsLocallyInjective J g)
    (hgs : PresheafOfModules.IsLocallySurjective J g)
    (hfi' : PresheafOfModules.IsLocallyInjective J f')
    (hfs' : PresheafOfModules.IsLocallySurjective J f')
    (hgi' : PresheafOfModules.IsLocallyInjective J g')
    (hgs' : PresheafOfModules.IsLocallySurjective J g')
    (e : P ≅ Q) (e' : P' ≅ Q') {φ : M ⟶ M'} {ψ : N ⟶ N'} {p : P ⟶ P'} {q : Q ⟶ Q'}
    (hφ : f ≫ φ.val = p ≫ f') (hψ : g ≫ ψ.val = q ≫ g')
    (hpq : p ≫ e'.hom = e.hom ≫ q) :
    φ ≫ (isoOfLocallyBijective f' g' hfi' hfs' hgi' hgs' e').hom =
      (isoOfLocallyBijective f g hfi hfs hgi hgs e).hom ≫ ψ :=
  have := hfi
  have := hfs
  have := hgi
  have := hgs
  have := hfi'
  have := hfs'
  have := hgi'
  have := hgs'
  isoOfIsLocallyBijective_naturality f g f' g' e e' hφ hψ hpq

end DCAG.SheafOfModules.TensorLocalProperties
