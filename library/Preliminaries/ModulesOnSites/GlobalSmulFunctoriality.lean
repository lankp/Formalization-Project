/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/GlobalSmulFunctoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionLinear
public import Preliminaries.ModulesOnSites.ComplexesDGCategoryBaseRing
public import Preliminaries.ModulesOnSites.Sheaf.TensorRightScalar

/-!
# Linear structures on sheaves of modules over an algebra, and functors respecting them

Let `R` be a commutative ring and `(C, O)` a site with a sheaf of commutative rings.  A ring
homomorphism `ψ : R →+* Γ(C, O)` makes the category of `O`-modules `R`-linear: `r ∈ R` acts on
`Hom(M, N)` by precomposition with multiplication by `ψ(r)`.  This file sets up that linear
structure and records the two ways a functor between categories of sheaves of modules is seen to
respect it:

* a pushforward of sheaves of modules along a continuous functor and a morphism of sheaves of
  rings carries multiplication by a global section `a` to multiplication by `b` as soon as the
  ring map carries `b` to `a` objectwise (a computation on sections);
* a left adjoint of such a pushforward does the same, by
  `CategoryTheory.Adjunction.map_endOfId`.

## Main definitions

* `DCAG.SheafOfModules.linearOver`: the `R`-linear structure on `O`-modules induced by
  `ψ : R →+* Γ(C, O)`.

## Main results

* `DCAG.SheafOfModules.map_globalSmul_of_adjunction`: a left adjoint of a functor respecting
  multiplication by global sections respects it too.
* `DCAG.SheafOfModules.linear_of_map_globalSmul`: a functor carrying multiplication by `ψ(r)`
  to multiplication by `ψ'(r)` is `R`-linear for the induced linear structures.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped IsMulCommutative

universe w v u v' u' r m

namespace DCAG.SheafOfModules

open DCAG.Cohomology.SiteModules

section Linear

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J RingCat.{r}) [∀ X : Cᵒᵖ, IsMulCommutative (O.obj.obj X)]
  {R : Type*} [CommRing R]

/-- **The `R`-linear structure on `O`-modules induced by a ring homomorphism
`ψ : R →+* Γ(C, O)`**: `r` acts by multiplication by the global section `ψ(r)`. -/
@[instance_reducible]
def linearOver (ψ : R →+* GlobalSectionRing O) : Linear R (_root_.SheafOfModules.{m} O) :=
  Linear.ofRingHom (D := _root_.SheafOfModules.{m} O) ψ

/-- For the linear structure `linearOver O ψ`, `a • 𝟙 M` is multiplication by the global section
`ψ a`. -/
lemma linearOver_smul_id (ψ : R →+* GlobalSectionRing O) (M : _root_.SheafOfModules.{m} O)
    (a : R) :
    letI := linearOver O ψ
    a • 𝟙 M = globalSmul O (ψ a) M := by
  change ψ a • 𝟙 M = _
  rw [globalSmul_eq_smul_id]

end Linear

section Functoriality

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  {O : Sheaf J RingCat.{r}} [∀ X : Cᵒᵖ, IsMulCommutative (O.obj.obj X)]
  {O' : Sheaf K RingCat.{r}} [∀ X : Dᵒᵖ, IsMulCommutative (O'.obj.obj X)]

/-- **A left adjoint of a functor respecting multiplication by global sections respects it
too.** -/
theorem map_globalSmul_of_adjunction
    {L : _root_.SheafOfModules.{m} O' ⥤ _root_.SheafOfModules.{m} O}
    {G : _root_.SheafOfModules.{m} O ⥤ _root_.SheafOfModules.{m} O'} (adj : L ⊣ G)
    (a : GlobalSectionRing O) (b : GlobalSectionRing O')
    (h : ∀ M, G.map (globalSmul O a M) = globalSmul O' b (G.obj M))
    (N : _root_.SheafOfModules.{m} O') :
    L.map (globalSmul O' b N) = globalSmul O a (L.obj N) :=
  adj.map_endOfId (a := globalSectionToEnd O' ⟨b.1, b.2⟩) (b := globalSectionToEnd O ⟨a.1, a.2⟩)
    h N

variable {R : Type*} [CommRing R]

/-- **A functor carrying multiplication by `ψ(r)` to multiplication by `ψ'(r)` is `R`-linear**
for the linear structures induced by `ψ` and `ψ'`. -/
theorem linear_of_map_globalSmul (ψ : R →+* GlobalSectionRing O)
    (ψ' : R →+* GlobalSectionRing O')
    (F : _root_.SheafOfModules.{m} O ⥤ _root_.SheafOfModules.{m} O')
    (h : ∀ (a : R) (M : _root_.SheafOfModules.{m} O),
      F.map (globalSmul O (ψ a) M) = globalSmul O' (ψ' a) (F.obj M)) :
    letI := linearOver O ψ
    letI := linearOver O' ψ'
    F.Linear R := by
  let _ : Linear R (_root_.SheafOfModules.{m} O) := linearOver O ψ
  let _ : Linear R (_root_.SheafOfModules.{m} O') := linearOver O' ψ'
  rw [Functor.linear_iff]
  intro M a
  rw [linearOver_smul_id, linearOver_smul_id, h]

end Functoriality

end DCAG.SheafOfModules

end
