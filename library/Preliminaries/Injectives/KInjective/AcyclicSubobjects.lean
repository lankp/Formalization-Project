/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/KInjective/AcyclicSubobjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-!
# Acyclic complexes and preimages of subobjects

## Main results

* `DCAG.Injectives.acyclic_right_of_shortExact`: if the first two terms of a short exact sequence of
  complexes are acyclic, then so is the third.
* `DCAG.Injectives.pullbackPreimage_shortExact`: the preimage in `Z` of a subobject `T` of the
  cokernel of `Y ⟶ Z` is an extension of `T` by `Y`.
* `DCAG.Injectives.acyclic_of_filtered_colimit`: an exact colimit of acyclic complexes is acyclic.

## References

* [Stacks Project, Tag 079L](https://stacks.math.columbia.edu/tag/079L)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace DCAG.Injectives

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The homology of an acyclic cochain complex vanishes in every degree. -/
private theorem isZero_homology_of_acyclic {K : CochainComplex C ℤ} (h : K.Acyclic) (n : ℤ) :
    IsZero (K.homology n) :=
  (HomologicalComplex.exactAt_iff_isZero_homology K n).1 (h n)

/-- If the first two terms of a short exact sequence of complexes are acyclic, then so is the
third. -/
theorem acyclic_right_of_shortExact
    (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact)
    (h₁ : S.X₁.Acyclic) (h₂ : S.X₂.Acyclic) : S.X₃.Acyclic := fun n ↦
  (HomologicalComplex.exactAt_iff_isZero_homology S.X₃ n).2 <|
    (hS.homology_exact₃ n (n + 1) (by simp)).isZero_X₂
      ((isZero_homology_of_acyclic h₂ n).eq_of_src _ _)
      ((isZero_homology_of_acyclic h₁ (n + 1)).eq_of_tgt _ _)

/-- Let `i : Y ⟶ Z` be a monomorphism and `T` a subobject of its cokernel. Then `i` factors
through the preimage of `T`, and `Y`, this preimage and `T` form a short exact sequence. -/
theorem pullbackPreimage_shortExact {Y Z : C}
    (i : Y ⟶ Z) [Mono i] (T : Subobject (cokernel i)) :
    ∃ s : Y ⟶ (Subobject.pullback (cokernel.π i)).obj T,
      s ≫ ((Subobject.pullback (cokernel.π i)).obj T).arrow = i ∧
      ∃ hs : s ≫ Subobject.pullbackπ (cokernel.π i) T = 0,
        ShortComplex.ShortExact
          (ShortComplex.mk s (Subobject.pullbackπ (cokernel.π i) T) hs) := by
  let hp := Subobject.isPullback (cokernel.π i) T
  let s := hp.lift (0 : Y ⟶ T) i (by simp)
  have hsj : s ≫ ((Subobject.pullback (cokernel.π i)).obj T).arrow = i := hp.lift_snd 0 i (by simp)
  have hs : s ≫ Subobject.pullbackπ (cokernel.π i) T = 0 := hp.lift_fst 0 i (by simp)
  have : Mono s := mono_of_mono_fac hsj
  have : Epi (Subobject.pullbackπ (cokernel.π i) T) := by
    rw [← hp.isoPullback_hom_fst]
    infer_instance
  refine ⟨s, hsj, hs, .mk' (ShortComplex.exact_of_f_is_kernel _
    (KernelFork.IsLimit.ofι' s hs fun {W} g hg ↦ ?_)) inferInstance inferInstance⟩
  have h : (g ≫ ((Subobject.pullback (cokernel.π i)).obj T).arrow) ≫ cokernel.π i = 0 := by
    rw [Category.assoc, ← hp.w, reassoc_of% hg, zero_comp]
  exact ⟨Abelian.monoLift i _ h, hp.hom_ext (by rw [Category.assoc, hs, comp_zero, hg])
    (by rw [Category.assoc, hsj, Abelian.monoLift_comp])⟩

/-- Let `s` be a monomorphism with `s ≫ q = 0`. Its subobject lies in the preimage along `q` of
every subobject. -/
theorem subobject_le_pullback_of_comp_zero {D : Type u}
    [Category.{v} D] [HasZeroMorphisms D] [HasPullbacks D] {X₀ Y₀ : D} (q : X₀ ⟶ Y₀)
    (T : Subobject Y₀) {S₀ : D} (s : S₀ ⟶ X₀) [Mono s]
    (h : s ≫ q = 0) : Subobject.mk s ≤ (Subobject.pullback q).obj T := by
  have hfac : T.Factors (s ≫ q) := by
    rw [h]
    exact (Subobject.factors_iff T 0).2 ⟨0, CategoryTheory.Limits.zero_comp⟩
  have hpull : ((Subobject.pullback q).obj T).Factors s :=
    (CategoryTheory.Limits.pullback_factors_iff q T s).2 hfac
  rw [← Subobject.mk_arrow ((Subobject.pullback q).obj T)]
  exact Subobject.mk_le_mk_of_comm (Subobject.factorThru _ _ hpull)
    (Subobject.factorThru_arrow _ _ hpull)

/-- A subobject on which `q` is zero lies in the preimage along `q` of every subobject. -/
theorem subobject_le_pullback_of_comp_zero_subobject {D : Type u}
    [Category.{v} D] [HasZeroMorphisms D] [HasPullbacks D] {X₀ Y₀ : D}
    (q : X₀ ⟶ Y₀) (S : Subobject X₀) (T : Subobject Y₀)
    (h : S.arrow ≫ q = 0) : S ≤ (Subobject.pullback q).obj T := by
  simpa only [Subobject.mk_arrow] using
    (subobject_le_pullback_of_comp_zero q T S.arrow h)

/-- A sequence of functors is exact if its values are exact. -/
private theorem exact_of_forall_exact_app {J : Type*} [Category* J] (S : ShortComplex (J ⥤ C))
    (h : ∀ j, (S.map ((evaluation J C).obj j)).Exact) : S.Exact := by
  have hF : JointlyReflectIsomorphisms fun j ↦ (evaluation J C).obj j :=
    ⟨fun f _ ↦ (NatTrans.isIso_iff_isIso_app f).2 fun j ↦
      inferInstanceAs (IsIso (((evaluation J C).obj j).map f))⟩
  exact (hF.exact_iff S).2 h

/-- If colimits of shape `J` are exact, then a colimit of shape `J` of acyclic complexes is acyclic.
-/
theorem acyclic_of_filtered_colimit.{t, q}
    {J : Type t} [Category.{q} J] [HasColimitsOfShape J C]
    [HasExactColimitsOfShape J C]
    (D : J ⥤ CochainComplex C ℤ) (c : Cocone D) (hc : IsColimit c)
    (hD : ∀ j, (D.obj j).Acyclic) : c.pt.Acyclic := by
  intro n
  let ev := HomologicalComplex.eval C (ComplexShape.up ℤ)
  let d := HomologicalComplex.dNatTrans C (ComplexShape.up ℤ)
  let S : ShortComplex (J ⥤ C) := ShortComplex.mk (Functor.whiskerLeft D (d (n - 1) n))
    (Functor.whiskerLeft D (d n (n + 1))) (by ext j; exact (D.obj j).d_comp_d _ _ _)
  have hS : S.Exact := exact_of_forall_exact_app S fun j ↦
    ((D.obj j).exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp)).1 (hD j n)
  have hcol := Limits.colim.exact_mapShortComplex hS
    (isColimitOfPreserves (ev (n - 1)) hc) (isColimitOfPreserves (ev n) hc)
    (isColimitOfPreserves (ev (n + 1)) hc) (c.pt.d (n - 1) n) (c.pt.d n (n + 1))
    (fun j ↦ (c.ι.app j).comm _ _) fun j ↦ (c.ι.app j).comm _ _
  exact (c.pt.exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp)).2 hcol

end DCAG.Injectives
