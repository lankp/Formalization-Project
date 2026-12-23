/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.EdgeMorphismOnARingedSite
import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.Exactness

/-!
# When the edge morphism of a right derived functor is an isomorphism

Let $F \colon A \to B$ be a left exact functor of abelian categories with right derived functor
$R \colon D(A) \to D(B)$.  The edge morphism $H^n(R(K)) \to F(H^n(K))$, natural in $K \in D(A)$, is
`Stacks.Cohomology.HypercohomologyEdge.HomologyComparison.derivedHomologyComparison`
([Stacks, Tag 0BKZ]).  This file shows that it is an isomorphism when the truncation of $K$ to the
degrees below $n$ has no contribution to $H^n(R(K))$ and $H^{n+1}(R(K))$.

## Main results

In the namespace `Stacks.Cohomology.HypercohomologyEdge.HomologyComparison`:

* `isIso_derivedHomologyComparison_app_of_isGE_self`: the edge morphism in degree $n$ is an
  isomorphism on objects in degrees $\ge n$.
* `isIso_derivedHomologyComparison_app_of_distinguished`: it is an isomorphism at $K$ when
  $H^n$ and $H^{n+1}$ of $R(\tau_{\le n - 1} K)$ vanish.

## References

* [Stacks, Tag 0BKZ]

## Tags

derived functor, edge morphism, truncation
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace Stacks.Cohomology.HypercohomologyEdge.HomologyComparison

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]

/-- For a left exact functor $F$ and a complex $I$ with $I^j = 0$ for $j < n$, the comparison
$H^n(F(I)) \to F(H^n(I))$ is an isomorphism. -/
theorem isIso_homologyComparison_of_isStrictlyGE_self (I : CochainComplex A ℤ) (n : ℤ)
    [I.IsStrictlyGE n] : IsIso (homologyComparison F I n) := by
  have hz : IsZero (I.X (n - 1)) := I.isZero_of_isStrictlyGE n (n - 1) (by lia)
  have h1 : IsIso (I.homologyπ n) :=
    I.isIso_homologyπ (n - 1) n (by simp) (hz.eq_of_src _ _)
  have h2 : IsIso (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homologyπ n) :=
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).isIso_homologyπ (n - 1) n (by simp)
      ((F.map_isZero hz).eq_of_src _ _)
  have h := homologyπ_comp_homologyComparison F I n
  exact IsIso.of_isIso_fac_left h

/-- For a distinguished triangle $X \to Y \to Z \to X[1]$ of a derived category with
$H^n(X) = H^{n+1}(X) = 0$, the map $H^n(Y) \to H^n(Z)$ is an isomorphism. -/
theorem isIso_homologyMap_mor₂_of_isZero {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _) (n : ℤ)
    (h₀ : IsZero ((DerivedCategory.homologyFunctor C n).obj T.obj₁))
    (h₁ : IsZero ((DerivedCategory.homologyFunctor C (n + 1)).obj T.obj₁)) :
    IsIso ((DerivedCategory.homologyFunctor C n).map T.mor₂) := by
  have : Mono ((DerivedCategory.homologyFunctor C n).map T.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT n).2 (h₀.eq_of_src _ _)
  have : Epi ((DerivedCategory.homologyFunctor C n).map T.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT n (n + 1) rfl).2
      (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

variable [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (R : DerivedCategory A ⥤ DerivedCategory B)
  (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
  [R.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
  (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
    I.IsKInjective ∧ QuasiIso f)

/-- For a left exact functor $F$ with right derived functor $R$ and an object $K$ whose cohomology
vanishes in degrees below $n$, the edge morphism $H^n(R(K)) \to F(H^n(K))$ is an isomorphism. -/
theorem isIso_derivedHomologyComparison_app_of_isGE_self (n : ℤ) (K : DerivedCategory A)
    [K.IsGE n] :
    IsIso ((derivedHomologyComparison F R α hA n).app K) := by
  obtain ⟨C, hC, ⟨iC⟩⟩ := K.exists_iso_Q_obj_of_isGE n
  obtain ⟨J, -, hJ⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE n C
  have := isIso_homologyComparison_of_isStrictlyGE_self F J.cocomplex n
  have hK := CochainComplex.isKInjective_of_injective J.cocomplex n
  have h := isIso_derivedHomologyComparison_app_of_isKInjective F R α hA n J.cocomplex hK
  exact (NatTrans.isIso_app_iff_of_iso (derivedHomologyComparison F R α hA n)
    (iC ≪≫ asIso (DerivedCategory.Q.map J.ι))).2 h

/-- Let $F$ be a left exact functor with right derived functor $R$, and $X \to K \to Y \to X[1]$ a
distinguished triangle with $X$ in degrees $\le n - 1$ and $Y$ in degrees $\ge n$.  If
$H^n(R(X)) = H^{n+1}(R(X)) = 0$, the edge morphism $H^n(R(K)) \to F(H^n(K))$ is an isomorphism:
by naturality it is that of $Y$. -/
theorem isIso_derivedHomologyComparison_app_of_distinguished (T : Triangle (DerivedCategory A))
    (hT : T ∈ distTriang _) (n : ℤ) [T.obj₁.IsLE (n - 1)] [T.obj₃.IsGE n]
    (h₀ : IsZero ((DerivedCategory.homologyFunctor B n).obj (R.obj T.obj₁)))
    (h₁ : IsZero ((DerivedCategory.homologyFunctor B (n + 1)).obj (R.obj T.obj₁))) :
    IsIso ((derivedHomologyComparison F R α hA n).app T.obj₂) := by
  let := Functor.IsRightDerivedFunctor.commShift R α
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ℤ
  have : R.IsTriangulated :=
    Stacks.DerivedFunctor.isTriangulated_of_isRightDerivedFunctor hA
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) R α
  have hA' := isIso_homologyMap_mor₂_of_isZero T hT n (T.obj₁.isZero_of_isLE (n - 1) n (by lia))
    (T.obj₁.isZero_of_isLE (n - 1) (n + 1) (by lia))
  have hB := isIso_homologyMap_mor₂_of_isZero (R.mapTriangle.obj T) (R.map_distinguished T hT) n
    h₀ h₁
  have h3 := isIso_derivedHomologyComparison_app_of_isGE_self F R α hA n T.obj₃
  have hn := (derivedHomologyComparison F R α hA n).naturality T.mor₂
  have h4 : IsIso ((R ⋙ DerivedCategory.homologyFunctor B n).map T.mor₂) := hB
  have h5 : IsIso ((DerivedCategory.homologyFunctor A n ⋙ F).map T.mor₂) :=
    inferInstanceAs (IsIso (F.map ((DerivedCategory.homologyFunctor A n).map T.mor₂)))
  exact IsIso.of_isIso_fac_right hn.symm

end Stacks.Cohomology.HypercohomologyEdge.HomologyComparison
