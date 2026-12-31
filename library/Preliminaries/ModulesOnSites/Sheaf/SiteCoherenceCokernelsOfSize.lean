/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentDerivedInternalHomCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules and docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernels

/-!
# Cokernels of coherent sheaves of modules on a site

Let `R` be a sheaf of rings on a site. The cokernel of a morphism of coherent sheaves of `R`-modules
is coherent. The universe of the sections of the modules is any universe in which presheaves of
abelian groups have a sheafification; in `DCAG.SheafOfModules.isCoherentOnSite_cokernel` it is that
of the sections of `R`.

## Main results

* `DCAG.SheafOfModules.isCoherentOnSite_cokernel'`: the cokernel is coherent.

## References

* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w m

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{m}] [HasSheafify J AddCommGrpCat.{m}]

/-- An epimorphism of sheaves of modules is locally surjective on the underlying presheaves. -/
theorem locallySurjective_val_of_epi {M N : SheafOfModules.{m} R} (f : M ⟶ N) [Epi f] :
    Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf R.obj).map f.val) := by
  have h := (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat
    ((SheafOfModules.toSheaf R).map f)).mpr inferInstance
  exact (Sheaf.isLocallySurjective_sheafToPresheaf_map_iff
    ((SheafOfModules.toSheaf R).map f)).mp h

/-- Let `f : M ⟶ N` be an epimorphism of sheaves of modules. Every section of `N` over `V` has
preimages over the members of a covering of `V`. -/
theorem exists_cover_preimage_of_epi' {M N : SheafOfModules.{m} R} (f : M ⟶ N) [Epi f]
    (V : C) (x : N.val.obj (op V)) :
    ∃ T : Sieve V, T ∈ J V ∧ ∀ (W : C) (g : W ⟶ V), T g →
      ∃ y : M.val.obj (op W), f.val.app (op W) y = N.val.restrictₛₗ g.op x := by
  have hls : Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf R.obj).map f.val) := locallySurjective_val_of_epi f
  refine ⟨Presheaf.imageSieve ((PresheafOfModules.toPresheaf R.obj).map f.val)
    (show ((PresheafOfModules.toPresheaf R.obj).obj N.val).obj (op V) from x),
    Presheaf.imageSieve_mem J _ _, ?_⟩
  intro W g hg
  obtain ⟨y, hy⟩ := hg
  exact ⟨y, hy⟩

/-- If `N` is of finite type, then so is the cokernel of every morphism `M ⟶ N`. -/
theorem isFiniteType_presheaf_cokernel' {M N : SheafOfModules.{m} R} (φ : M ⟶ N)
    (hN : PresheafOfModules.IsFiniteType J N.val) :
    PresheafOfModules.IsFiniteType J (cokernel φ).val :=
  isFiniteType_of_locallySurjective (cokernel.π φ).val
    (exists_cover_preimage_of_epi' (cokernel.π φ)) hN

/-- If `M` is of finite type, then so is the image of every morphism `φ : M ⟶ N`, the kernel of
`N ⟶ coker φ`. -/
theorem isFiniteType_kerObj_cokernelπ' {M N : SheafOfModules.{m} R} (φ : M ⟶ N)
    (hM : PresheafOfModules.IsFiniteType J M.val) :
    PresheafOfModules.IsFiniteType J (_root_.SheafOfModules.kerObj (cokernel.π φ)).val := by
  let e : _root_.SheafOfModules.kerObj (cokernel.π φ) ≅ kernel (cokernel.π φ) :=
    (_root_.SheafOfModules.kerIsLimit (cokernel.π φ)).conePointUniqueUpToIso
      (limit.isLimit (parallelPair (cokernel.π φ) 0))
  have hι : e.hom ≫ kernel.ι (cokernel.π φ) = _root_.SheafOfModules.kerIota (cokernel.π φ) :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  have hfac : _root_.SheafOfModules.kerLift φ (cokernel.condition φ) ≫ e.hom
      = Abelian.factorThruImage φ := by
    rw [← cancel_mono (kernel.ι (cokernel.π φ)), Category.assoc, hι,
      _root_.SheafOfModules.kerLift_comp, kernel.lift_ι]
  have hepi : Epi (_root_.SheafOfModules.kerLift φ (cokernel.condition φ)) := by
    have h1 : _root_.SheafOfModules.kerLift φ (cokernel.condition φ)
        = Abelian.factorThruImage φ ≫ e.inv := by
      rw [← hfac, Category.assoc, e.hom_inv_id, Category.comp_id]
    rw [h1]
    exact epi_comp' (Abelian.instEpiFactorThruImage φ) (IsIso.epi_of_iso e.inv)
  exact isFiniteType_of_locallySurjective
    (_root_.SheafOfModules.kerLift φ (cokernel.condition φ)).val
    (exists_cover_preimage_of_epi' (_root_.SheafOfModules.kerLift φ (cokernel.condition φ))) hM

omit [J.WEqualsLocallyBijective AddCommGrpCat.{m}] [HasSheafify J AddCommGrpCat.{m}] in
/-- A finite intersection of covering sieves is covering. -/
private lemma finset_inf_mem {U : C} {ι : Type*} {T : ι → Sieve U} (s : Finset ι)
    (hT : ∀ i, T i ∈ J U) : s.inf T ∈ J U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simpa using J.intersection_covering (hT i) ih

/-- The cokernel of a morphism of coherent sheaves of modules is coherent. -/
theorem isCoherentOnSite_cokernel' {M N : SheafOfModules.{m} R} (φ : M ⟶ N)
    (hM : _root_.SheafOfModules.IsCoherentOnSite M)
    (hN : _root_.SheafOfModules.IsCoherentOnSite N) :
    _root_.SheafOfModules.IsCoherentOnSite (cokernel φ) := by
  refine .mk' (isFiniteType_presheaf_cokernel' φ hN.isFiniteType) ?_
  intro U n t
  choose Tl hTl hTlift using fun j : Fin n ↦
    exists_cover_preimage_of_epi' (cokernel.π φ) U (t j)
  obtain ⟨I, A, hA, hgenL⟩ :=
    (isFiniteType_kerObj_cokernelπ' φ hM.isFiniteType).exists_generators
  refine isFiniteType_relations_of_cover _ t
    (J.intersection_covering (finset_inf_mem Finset.univ hTl) (hA U)) ?_
  intro V g hg
  have hlift (j : Fin n) : ∃ y : N.val.obj (op V),
      (cokernel.π φ).val.app (op V) y = (cokernel φ).val.restrictₛₗ g.op (t j) :=
    hTlift j V g ((Finset.inf_le (Finset.mem_univ j) : Finset.univ.inf Tl ≤ Tl j) _ hg.1)
  choose t' ht' using hlift
  obtain ⟨i, ⟨a⟩⟩ := (Sieve.mem_ofObjects_iff A g).mp hg.2
  obtain ⟨q, l, hl⟩ := hgenL i
  exact isFiniteType_relations_of_lift (cokernel.π φ).val
    (_root_.SheafOfModules.kerSubmodule (cokernel.π φ)).toSubmodule
    (_root_.SheafOfModules.mem_kerSubmodule (cokernel.π φ))
    _ t' ht'
    (fun k ↦ (_root_.SheafOfModules.kerObj (cokernel.π φ)).val.restrictₛₗ a.op (l k))
    (Sectionwise.generates_restrict a l hl) hN.kernel_isFiniteType

end DCAG.SheafOfModules

end
