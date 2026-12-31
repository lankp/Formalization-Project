/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/LocalImageSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.SitesAndSheaves.Sheafification.LocalRepresentatives

/-!
# Epimorphisms of abelian sheaves are locally surjective

## Main results

* `DCAG.Sites.LocalImage.epi_localSurjective`: an epimorphism of sheaves of abelian groups is
  locally surjective.

## Implementation notes

`CategoryTheory.Sheaf.isLocallySurjective_iff_epi'` needs `J.WEqualsLocallyBijective`, which is
not known if the universe of the groups is independent of the site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite

universe w v u

namespace DCAG.Sites.LocalImage

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{w}] {F G : Sheaf J AddCommGrpCat.{w}} (g : F ⟶ G)

/-- An epimorphism of abelian sheaves is locally surjective. -/
theorem epi_localSurjective [Epi g] : Sheaf.IsLocallySurjective g := by
  obtain ⟨R, hR, ι, π, hι, hπ, h⟩ := DCAG.Sheafification.exists_localImage J g.hom G.property
  let i : (⟨R, hR⟩ : Sheaf J AddCommGrpCat.{w}) ⟶ G := ⟨ι⟩
  let p : F ⟶ (⟨R, hR⟩ : Sheaf J AddCommGrpCat.{w}) := ⟨π⟩
  have : Mono i := (sheafToPresheaf J AddCommGrpCat.{w}).mono_of_mono_map hι
  have : Epi i := epi_of_epi_fac (show p ≫ i = g from Sheaf.hom_ext hπ)
  have := isIso_of_mono_of_epi i
  have : IsIso i.hom := inferInstanceAs (IsIso ((sheafToPresheaf J AddCommGrpCat.{w}).map i))
  refine ⟨fun {U} s ↦ ?_⟩
  obtain ⟨x, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective
    (i.hom.app (op U))).mp inferInstance).surjective s
  exact h _ x

end DCAG.Sites.LocalImage
