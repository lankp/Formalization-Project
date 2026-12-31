/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherent/Homology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent

/-!
# Cohomology of `m`-pseudo-coherent complexes

Let `K` be an `m`-pseudo-coherent object of `D(R)`.  If `H^i(K) = 0` for `i > m`, then `H^m(K)` is a
finite module; if `H^i(K) = 0` for `i > m + 1`, then `H^{m+1}(K)` is finitely presented.

## References

* [Stacks Project, Tag 064S](https://stacks.math.columbia.edu/tag/064S)
-/

@[expose] public section

-- Needed so the `HomologicalComplex.sc`/`sc'` normalisations below close by `rfl`.

open CategoryTheory Limits
open DCAG.PseudoCoherence

universe u v

/-! ## Auxiliary lemmas about bounded cochain complexes of finite free modules -/

/-- The "split off the top summand" step.  Given an `R`-linear map `f : A → B`
out of a finite projective module `A` whose image `range f` is projective, the
kernel `ker f` is finite and projective.  (The surjection `A ↠ range f` splits
because `range f` is projective, exhibiting `ker f` as a direct summand of `A`.) See also
[SGA, 6 I 1.3]. -/
private theorem finite_projective_ker {R A B : Type*} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [Module.Finite R A] [Module.Projective R A] (f : A →ₗ[R] B)
    (hrangeProj : Module.Projective R (LinearMap.range f)) :
    Module.Finite R (LinearMap.ker f) ∧ Module.Projective R (LinearMap.ker f) := by
  set g : A →ₗ[R] (LinearMap.range f) := f.rangeRestrict
  have hgsurj : Function.Surjective g := f.surjective_rangeRestrict
  have hgker : LinearMap.ker g = LinearMap.ker f := LinearMap.ker_rangeRestrict f
  have : Module.FinitePresentation R (LinearMap.range f) :=
    Module.finitePresentation_of_projective R (LinearMap.range f)
  refine ⟨?_, ?_⟩
  · have hfg : (LinearMap.ker g).FG := Module.FinitePresentation.fg_ker g hgsurj
    rw [hgker] at hfg
    exact Module.Finite.iff_fg.mpr hfg
  · obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hgsurj
    have hmem : ∀ x : A, x - s (g x) ∈ LinearMap.ker g := by
      intro x
      simp only [LinearMap.mem_ker, map_sub]
      have : g (s (g x)) = g x := by simpa using LinearMap.congr_fun hs (g x)
      rw [this, sub_self]
    let r : A →ₗ[R] LinearMap.ker g :=
      (LinearMap.id - s ∘ₗ g).codRestrict (LinearMap.ker g) hmem
    have hsplit : r ∘ₗ (LinearMap.ker g).subtype = LinearMap.id := by
      ext x
      simp only [r, LinearMap.codRestrict, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.sub_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have hx : g x = 0 := x.property
      simp [hx]
    have hp : Module.Projective R (LinearMap.ker g) :=
      Module.Projective.of_split (LinearMap.ker g).subtype r hsplit
    rwa [hgker] at hp

/-- Core module-theoretic induction.  For a ℤ-indexed family of finitely generated
projective modules `M i` with maps `f i : M i →ₗ[R] M (i + 1)`, where `M i` is trivial for
`i > b` and the family is exact (`range (f i) = ker (f (i + 1))`) for `i ≥ m`, the cycle
module `ker (f m)` is finite and projective. -/
private theorem finite_projective_ker_of_exact {R : Type*} [Ring R] (M : ℤ → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (f : ∀ i, M i →ₗ[R] M (i + 1))
    (hfin : ∀ i, Module.Finite R (M i)) (hproj : ∀ i, Module.Projective R (M i)) (m b : ℤ)
    (hb : ∀ i, b < i → Subsingleton (M i))
    (hex : ∀ i, m ≤ i → LinearMap.range (f i) = LinearMap.ker (f (i + 1))) :
    Module.Finite R (LinearMap.ker (f m)) ∧ Module.Projective R (LinearMap.ker (f m)) := by
  have hzero : ∀ i, b < i →
      Module.Finite R (LinearMap.ker (f i)) ∧ Module.Projective R (LinearMap.ker (f i)) := by
    intro i hbi
    have := hb i hbi
    have : Subsingleton (LinearMap.ker (f i)) := inferInstance
    exact ⟨Module.Finite.of_finite, inferInstance⟩
  have key : ∀ n : ℕ, ∀ i : ℤ, m ≤ i → (b + 1 - i).toNat ≤ n →
      Module.Finite R (LinearMap.ker (f i)) ∧ Module.Projective R (LinearMap.ker (f i)) := by
    intro n
    induction n with
    | zero => exact fun i _ hn ↦ hzero i (by lia)
    | succ n ih =>
      intro i hi hn
      by_cases hbi : b < i
      · exact hzero i hbi
      · have hi1 : m ≤ i + 1 := by lia
        have hn1 : (b + 1 - (i + 1)).toNat ≤ n := by lia
        obtain ⟨-, hrangeProj⟩ := ih (i + 1) hi1 hn1
        rw [← hex i hi] at hrangeProj
        have := hfin i
        have := hproj i
        exact finite_projective_ker (f i) hrangeProj
  exact key (b + 1 - m).toNat m le_rfl le_rfl

namespace CochainComplex

/-- If `H^{i+1}(E) = 0`, then the range of `d^i` is the kernel of `d^{i+1}`. -/
private theorem range_d_eq_ker_d_of_isZero_homology {R : Type*} [Ring R]
    (E : CochainComplex (ModuleCat R) ℤ) (i : ℤ)
    (h : IsZero ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ)
      (i + 1)).obj E)) :
    LinearMap.range (E.d i (i + 1)).hom = LinearMap.ker (E.d (i + 1) (i + 1 + 1)).hom := by
  have hExactAt : E.ExactAt (i + 1) := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr h
  have hprev : (ComplexShape.up ℤ).prev (i+1) = i := by simp
  have hnext : (ComplexShape.up ℤ).next (i+1) = i+1+1 := by simp
  rw [HomologicalComplex.exactAt_iff' E i (i+1) (i+1+1) hprev hnext,
    ShortComplex.moduleCat_exact_iff_range_eq_ker] at hExactAt
  have hf : (E.sc' i (i+1) (i+1+1)).f = E.d i (i+1) := by simp [HomologicalComplex.sc']
  have hg : (E.sc' i (i+1) (i+1+1)).g = E.d (i+1) (i+1+1) := by simp [HomologicalComplex.sc']
  rwa [hf, hg] at hExactAt

/-- The kernel of the right map of `E.sc m` is the module of degree-`m` cycles `ker d^m`. -/
private theorem ker_sc_g_eq_ker_d {R : Type*} [Ring R] (E : CochainComplex (ModuleCat R) ℤ)
    (m : ℤ) : LinearMap.ker (E.sc m).g.hom = LinearMap.ker (E.d m (m + 1)).hom := by
  change LinearMap.ker (E.d m ((ComplexShape.up ℤ).next m)).hom = _
  rw [show (ComplexShape.up ℤ).next m = m + 1 from by simp]

/-- Bridge: finiteness of the degree-`m` cycles `ker d^m` gives finiteness of `H^m(E)`,
since the latter is a quotient of the former. -/
private theorem finite_homology_of_finite_cycles {R : Type*} [Ring R]
    (E : CochainComplex (ModuleCat R) ℤ) (m : ℤ)
    (hker : Module.Finite R (LinearMap.ker (E.d m (m + 1)).hom)) :
    Module.Finite R
      ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) m).obj E) := by
  have hcyc : Module.Finite R (LinearMap.ker ((E.sc m).g).hom) := by
    rwa [ker_sc_g_eq_ker_d]
  have hH : Module.Finite R ((E.sc m).moduleCatLeftHomologyData.H) := by
    unfold ShortComplex.moduleCatLeftHomologyData; dsimp only; infer_instance
  have hiso : (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) m).obj E
      ≅ (E.sc m).moduleCatLeftHomologyData.H :=
    ShortComplex.moduleCatHomologyIso (E.sc m)
  exact Module.Finite.equiv (hiso.symm.toLinearEquiv)

/-- For a cochain complex `E` of finite free `R`-modules vanishing above degree `b`, whose
cohomology vanishes above degree `m`, the degree-`m` cycle module `ker d^m` is finite and
projective. -/
private theorem finite_projective_cycles_of_finiteFree {R : Type*} [Ring R]
    (E : CochainComplex (ModuleCat R) ℤ) (m b : ℤ) [E.IsStrictlyLE b]
    (hfree : ∀ i : ℤ, Module.Free R (E.X i) ∧ Module.Finite R (E.X i))
    (hvanish : ∀ i : ℤ, m < i →
      IsZero ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) i).obj E)) :
    Module.Finite R (LinearMap.ker (E.d m (m + 1)).hom) ∧
      Module.Projective R (LinearMap.ker (E.d m (m + 1)).hom) := by
  let M : ℤ → Type _ := fun i ↦ ↥(E.X i)
  let f : ∀ i, M i →ₗ[R] M (i + 1) := fun i ↦ (E.d i (i + 1)).hom
  exact finite_projective_ker_of_exact M f (fun i ↦ (hfree i).right)
    (fun i ↦ have := (hfree i).left; inferInstance) m b
    (fun i hi ↦ ModuleCat.subsingleton_of_isZero (E.isZero_of_isStrictlyLE b i hi))
    (fun i hi ↦ range_d_eq_ker_d_of_isZero_homology E i (hvanish (i + 1) (by lia)))

/-- If `E` is a cochain complex of finite free `R`-modules vanishing above degree `b`, with
`H^i(E) = 0` for all `i > m`, then `H^m(E)` is a finite `R`-module. See also [SGA, 6 I 2.1.1]. -/
theorem finite_homology_of_finiteFree {R : Type*} [Ring R]
    (E : CochainComplex (ModuleCat R) ℤ) (m b : ℤ) [E.IsStrictlyLE b]
    (hfree : ∀ i : ℤ, Module.Free R (E.X i) ∧ Module.Finite R (E.X i))
    (hvanish : ∀ i : ℤ, m < i →
      IsZero ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) i).obj E)) :
    Module.Finite R
      ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) m).obj E) :=
  finite_homology_of_finite_cycles E m
    (finite_projective_cycles_of_finiteFree E m b hfree hvanish).left

/-- Finite-presentation bridge: if the degree-`m+1` cycles `ker d^{m+1}` are finitely
presented (which holds when they are finite and projective) and `E^m` is finite, then
`H^{m+1}(E)` is finitely presented, being the quotient of the finitely-presented cycle
module by the finitely-generated image of `d^m`. -/
private theorem finitePresentation_homology_succ_of_finitePresentation_cycles {R : Type*} [Ring R]
    (E : CochainComplex (ModuleCat R) ℤ) (m : ℤ)
    [Module.Finite R (E.X m)]
    (hker : Module.FinitePresentation R (LinearMap.ker (E.d (m + 1) (m + 1 + 1)).hom)) :
    Module.FinitePresentation R
      ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) (m + 1)).obj E) := by
  have hkerS : Module.FinitePresentation R (LinearMap.ker ((E.sc (m+1)).g).hom) := by
    rwa [ker_sc_g_eq_ker_d]
  have hX1 : Module.Finite R (E.sc (m+1)).X₁ := by
    have h : (E.sc (m+1)).X₁ = E.X m := by simp [HomologicalComplex.sc]
    rw [h]; infer_instance
  have hrangeFG : (LinearMap.range (E.sc (m+1)).moduleCatToCycles).FG :=
    Module.Finite.iff_fg.mp inferInstance
  have hHfp : Module.FinitePresentation R
      (↥(LinearMap.ker ((E.sc (m+1)).g).hom) ⧸
        LinearMap.range (E.sc (m+1)).moduleCatToCycles) :=
    Module.finitePresentation_of_surjective
      (LinearMap.range (E.sc (m+1)).moduleCatToCycles).mkQ
      (LinearMap.range (E.sc (m+1)).moduleCatToCycles).mkQ_surjective
      (by rwa [Submodule.ker_mkQ])
  have hHeq : (E.sc (m+1)).moduleCatLeftHomologyData.H =
      ModuleCat.of R (↥((E.sc (m+1)).g.hom).ker ⧸ (E.sc (m+1)).moduleCatToCycles.range) :=
    ShortComplex.moduleCatLeftHomologyData_H (E.sc (m+1))
  have : Module.FinitePresentation R ((E.sc (m+1)).moduleCatLeftHomologyData.H) := by
    rwa [hHeq]
  have hiso : (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) (m+1)).obj E
      ≅ (E.sc (m+1)).moduleCatLeftHomologyData.H :=
    ShortComplex.moduleCatHomologyIso (E.sc (m+1))
  exact Module.FinitePresentation.of_equiv hiso.symm.toLinearEquiv

/-- If `E` is a cochain complex of finite free `R`-modules vanishing above degree `b`, with
`H^i(E) = 0` for all `i > m + 1`, then `H^{m+1}(E)` is a finitely presented `R`-module. See also
[SGA, 6 I 2.1.1]. -/
theorem finitePresentation_homology_succ_of_finiteFree {R : Type*} [Ring R]
    (E : CochainComplex (ModuleCat R) ℤ) (m b : ℤ) [E.IsStrictlyLE b]
    (hfree : ∀ i : ℤ, Module.Free R (E.X i) ∧ Module.Finite R (E.X i))
    (hvanish : ∀ i : ℤ, m + 1 < i →
      IsZero ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) i).obj E)) :
    Module.FinitePresentation R
      ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) (m + 1)).obj E) := by
  obtain ⟨_, _⟩ := finite_projective_cycles_of_finiteFree E (m + 1) b hfree hvanish
  have : Module.Finite R (E.X m) := (hfree m).right
  exact finitePresentation_homology_succ_of_finitePresentation_cycles E m
    (Module.finitePresentation_of_projective R (LinearMap.ker (E.d (m + 1) (m + 1 + 1)).hom))

end CochainComplex

/-! ## Transport from `H^*(E)` to `H^*(K)` -/

namespace PseudoCoherence

/-- If `H^i(α)` is an isomorphism for `α : Q(E) ⟶ K` and `H^i(K) = 0`, then `H^i(E) = 0`. -/
private theorem isZero_homology_of_isIso_map {R : Type u} [Ring R]
    [HasDerivedCategory (ModuleCat.{v} R)] (E : CochainComplex (ModuleCat.{v} R) ℤ)
    {K : DerivedCategory (ModuleCat.{v} R)} (α : (DerivedCategory.Q).obj E ⟶ K) (i : ℤ)
    (hα : IsIso ((DerivedCategory.homologyFunctor (ModuleCat R) i).map α))
    (hK : IsZero ((DerivedCategory.homologyFunctor (ModuleCat R) i).obj K)) :
    IsZero ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) i).obj E) :=
  (hK.of_iso (asIso ((DerivedCategory.homologyFunctor (ModuleCat R) i).map α))).of_iso
    (bridgeIso E i).symm

/-- Statement 1 (Stacks 064S). If `K^•` is `m`-pseudo-coherent and `H^i(K^•) = 0`
for all `i > m`, then `H^m(K^•)` is a finite type `R`-module. -/
@[stacks 064S "(1)"]
theorem finite_homology_of_isPseudoCoherentFrom {R : Type u} [Ring R]
    [HasDerivedCategory (ModuleCat.{v} R)] (K : DerivedCategory (ModuleCat.{v} R))
    (m : ℤ) (hK : IsPseudoCoherentFrom K m)
    (hvanish : ∀ i : ℤ, m < i →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat R) i).obj K)) :
    Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat R) m).obj K) := by
  obtain ⟨E, hE, α, hiso, hepi⟩ := hK
  obtain ⟨b, _⟩ := hE.upperBound
  have hEvanish : ∀ i : ℤ, m < i →
      IsZero ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) i).obj E) :=
    fun i hi ↦ isZero_homology_of_isIso_map E α i (hiso i hi) (hvanish i hi)
  have hEfin : Module.Finite R
      ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) m).obj E) :=
    E.finite_homology_of_finiteFree m b (fun i ↦ (hE.finiteFree i).symm) hEvanish
  have hQEfin : Module.Finite R
      ((DerivedCategory.homologyFunctor (ModuleCat R) m).obj ((DerivedCategory.Q).obj E)) :=
    Module.Finite.equiv (bridgeIso E m).symm.toLinearEquiv
  have hsurj : Function.Surjective
      ⇑(ConcreteCategory.hom ((DerivedCategory.homologyFunctor (ModuleCat R) m).map α)) := by
    rwa [← ModuleCat.epi_iff_surjective]
  exact Module.Finite.of_surjective
    (ModuleCat.Hom.hom ((DerivedCategory.homologyFunctor (ModuleCat R) m).map α)) hsurj

/-- Statement 2 (Stacks 064S). If `K^•` is `m`-pseudo-coherent and `H^i(K^•) = 0`
for all `i > m + 1`, then `H^{m+1}(K^•)` is a finitely presented `R`-module. -/
@[stacks 064S "(2)"]
theorem finitePresentation_homology_succ_of_isPseudoCoherentFrom {R : Type u} [Ring R]
    [HasDerivedCategory (ModuleCat.{v} R)] (K : DerivedCategory (ModuleCat.{v} R))
    (m : ℤ) (hK : IsPseudoCoherentFrom K m)
    (hvanish : ∀ i : ℤ, m + 1 < i →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat R) i).obj K)) :
    Module.FinitePresentation R
      ((DerivedCategory.homologyFunctor (ModuleCat R) (m + 1)).obj K) := by
  obtain ⟨E, hE, α, hiso, -⟩ := hK
  obtain ⟨b, _⟩ := hE.upperBound
  have hEvanish : ∀ i : ℤ, m + 1 < i →
      IsZero ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) i).obj E) :=
    fun i hi ↦ isZero_homology_of_isIso_map E α i (hiso i (by lia)) (hvanish i hi)
  have hEfp : Module.FinitePresentation R
      ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) (m + 1)).obj E) :=
    E.finitePresentation_homology_succ_of_finiteFree m b
      (fun i ↦ (hE.finiteFree i).symm) hEvanish
  have hQEfp : Module.FinitePresentation R
      ((DerivedCategory.homologyFunctor (ModuleCat R) (m + 1)).obj
        ((DerivedCategory.Q).obj E)) :=
    Module.FinitePresentation.of_equiv (bridgeIso E (m + 1)).symm.toLinearEquiv
  have hiso1 : IsIso ((DerivedCategory.homologyFunctor (ModuleCat R) (m + 1)).map α) :=
    hiso (m + 1) (by lia)
  exact Module.FinitePresentation.of_equiv
    (asIso ((DerivedCategory.homologyFunctor (ModuleCat R) (m + 1)).map α)).toLinearEquiv

end PseudoCoherence
