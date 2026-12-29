/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreeSigmaYonedaFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FreeSigmaYoneda
public import Preliminaries.ModulesOnSites.Sheaf.FlatCoverOfSize

/-!
# Free sheaves of modules on coproducts of representables are flat

The free sheaf of `O`-modules on a coproduct of representable presheaves,
`DCAG.SheafOfModules.SigmaYoneda.freeSigmaYoneda`, is flat: its underlying presheaf is
objectwise free, hence flat (Stacks 03ES), and sheafification preserves flatness (Stacks 03ET).
-/

@[expose] public section

open CategoryTheory

namespace DCAG.SheafOfModules.SigmaYoneda

universe u u₁

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {C : Type u₁} [Category.{u} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- **The free sheaf of modules on a coproduct of representables is flat.** -/
theorem isFlat_freeSigmaYoneda (O : Sheaf J CommRingCat.{u}) {ι : Type u} (V : ι → C) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u₁, u, u} (O := O)
      (freeSigmaYoneda (DCAG.SheafOfModules.Tensor.ringSheaf O) V) := by
  let a : O.obj ⋙ forget₂ CommRingCat RingCat ⟶ (DCAG.SheafOfModules.Tensor.ringSheaf O).obj :=
    𝟙 _
  have : Presheaf.IsLocallyInjective J a :=
    Presheaf.isLocallyInjective_of_injective J a fun _ _ _ h ↦ h
  have : Presheaf.IsLocallySurjective J a :=
    Presheaf.isLocallySurjective_of_surjective J a fun _ x ↦ ⟨x, rfl⟩
  exact DCAG.SheafOfModules.FlatSheafification.isFlat_sheafification J (O := O.obj)
    (Osharp := O) a ((PresheafOfModules.free _).obj (sigmaYoneda V))
    (AlgebraicGeometry.SheafOfModules.PresheafOfModules.isFlat_of_objectwise_flat _ fun U ↦
      inferInstanceAs (Module.Flat (O.obj.obj U) ((sigmaYoneda V).obj U →₀ O.obj.obj U)))

end DCAG.SheafOfModules.SigmaYoneda
