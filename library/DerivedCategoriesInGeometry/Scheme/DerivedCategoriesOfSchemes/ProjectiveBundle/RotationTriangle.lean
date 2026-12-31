/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCoherentComplexes
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.DivisorOfDegreeOne
public import SchemeTheory.Varieties.Curves.LargeDegreeVanishing
public import TriangulatedCategories.DivisorAdjunction

/-!
# The rotation triangle of a divisor of degree one

Let $\iota \colon H \to P$ be a divisor of class $\varpi^*\nu \otimes \mathcal{O}(1)$ in a flat
scheme $\varpi \colon P \to S$, with projection $\pi$, and let $H$ contain the inverse image $D$ of
a closed subscheme $i \colon Z \to S$, with $p \colon D \to Z$ and $j \colon D \to H$.

## Main results

* `DCAG.Duality.exists_distinguished_rotation`: for a quasi-coherent module $G$ on $Z$ a triangle
  $\pi^*i_*G \to j_*p^*G \to j_*p^*(G \otimes i^*\nu^{-1})(-1)[2]$.

## References

* [JL22] Q. Jiang, N. C. Leung, *Derived categories of projectivizations and flops*, Section 2.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Pretriangulated

universe u

namespace DCAG.Duality

open DerivedPushforward DCAG.Divisors DCAG.CayleyTrick

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

local notation "Lp" => quasiCoherentDerivedPullback'
local notation "Rp" => DerivedPushforward.qcqsRestrictedDerivedPushforward
local notation "adjQ" f:max => quasiCoherentDerivedAdjunction f
  (isQuasicoherent_homology_derivedPullback' f)
  (isQuasicoherent_homology_derivedPushforward_of_qcqs f)

section Rotation

variable {P S Z H D : Scheme.{u}} [CompactSpace S] [CompactSpace H] {ϖ : P ⟶ S} [Flat ϖ]
  [QuasiCompact ϖ] [QuasiSeparated ϖ] {ι : H ⟶ P} [IsClosedImmersion ι]
  [IsEffectiveCartierDivisor ι.ker] {i : Z ⟶ S} [IsClosedImmersion i] {j : D ⟶ H}
  [IsClosedImmersion j] {p : D ⟶ Z} [Flat p] [QuasiCompact p] [QuasiSeparated p]
  (sq : IsPullback (j ≫ ι) p ϖ i) {π : H ⟶ S} (hπ : ι ≫ ϖ = π)
  {ν ν' : S.Modules} (hν : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property ν)
  (hν' : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property ν')
  (eν : lineSingle ν hν ⊗ lineSingle ν' hν' ≅ 𝟙_ _)
  {L L' : P.Modules} (hL : SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property L)
  (hL' : SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property L')
  (eL : lineSingle L hL ⊗ lineSingle L' hL' ≅ 𝟙_ _)
  (k : lineSingle (divisorSheaf ι.ker) (isInvertible_divisorSheaf _) ≅
    (Lp ϖ).obj (lineSingle ν hν) ⊗ lineSingle L hL)

omit [CompactSpace S] [Flat ϖ] [QuasiCompact ϖ] [QuasiSeparated ϖ] [IsClosedImmersion ι]
  [IsEffectiveCartierDivisor ι.ker] [IsClosedImmersion i] [QuasiCompact p] [QuasiSeparated p] in
/-- For a quasi-coherent module $G$ on $Z$ the complex $j_*p^*(G \otimes i^*\nu) \otimes L$, with
invertible $\nu$ and $L$, is a quasi-coherent module in degree zero. -/
theorem exists_iso_single_push_pull_tensor (G : Z.Modules) [G.IsQuasicoherent] :
    ∃ (Y : H.Modules) (_ : Y.IsQuasicoherent), Nonempty
      ((Rp j).obj ((Lp p).obj (singleQuasiCoherentDegreeZero G ⊗
        (Lp i).obj (lineSingle ν' hν'))) ⊗ (Lp ι).obj (lineSingle L' hL') ≅
          singleQuasiCoherentDegreeZero Y) := by
  obtain ⟨A, _, ⟨a⟩⟩ := exists_iso_single_tensor_pullback i G hν'
  obtain ⟨B, _, ⟨b⟩⟩ := nonempty_iso_pullback_single_of_flat p A
  have : ((Scheme.Modules.pushforward j).obj B).IsQuasicoherent := inferInstance
  obtain ⟨d⟩ := nonempty_iso_pushforward_quasiCoherentSingle j B
  obtain ⟨E, hE, ⟨x⟩⟩ := exists_iso_single_tensor_pullback ι
    ((Scheme.Modules.pushforward j).obj B) hL'
  exact ⟨E, hE, ⟨whiskerRightIso ((Rp j).mapIso ((Lp p).mapIso a ≪≫ b) ≪≫ d) _ ≪≫ x⟩⟩

/-- The first and the third object of a distinguished triangle can be replaced by isomorphic
ones. -/
private lemma exists_distinguished_of_iso {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {A A' K E E' : C}
    {f : A ⟶ K} {q : K ⟶ E} {d : E ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f q d ∈ distTriang C)
    (w : A ≅ A') (c : E ≅ E') : ∃ (f' : A' ⟶ K) (g' : K ⟶ E') (h' : E' ⟶ A'⟦(1 : ℤ)⟧),
      Triangle.mk f' g' h' ∈ distTriang C :=
  ⟨w.inv ≫ f, q ≫ c.hom, c.inv ≫ d ≫ w.hom⟦(1 : ℤ)⟧', isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ w.symm (Iso.refl _) c.symm (by simp) (by simp)
      (by simp [← Functor.map_comp]))⟩

include sq hπ eν eL k in
/-- **The rotation triangle.**  For a quasi-coherent module $G$ on $Z$ there is a distinguished
triangle $\pi^*i_*G \to j_*p^*G \to (j_*p^*(G \otimes i^*\nu^{-1}) \otimes \mathcal{O}(-1))[2]$. -/
theorem exists_distinguished_rotation (G : Z.Modules) [G.IsQuasicoherent] :
    ∃ (f : (Lp π).obj ((Rp i).obj (singleQuasiCoherentDegreeZero G)) ⟶
        (Rp j).obj ((Lp p).obj (singleQuasiCoherentDegreeZero G)))
      (g : (Rp j).obj ((Lp p).obj (singleQuasiCoherentDegreeZero G)) ⟶
        ((Rp j).obj ((Lp p).obj (singleQuasiCoherentDegreeZero G ⊗
          (Lp i).obj (lineSingle ν' hν'))) ⊗ (Lp ι).obj (lineSingle L' hL'))⟦(2 : ℤ)⟧)
      (h : ((Rp j).obj ((Lp p).obj (singleQuasiCoherentDegreeZero G ⊗
          (Lp i).obj (lineSingle ν' hν'))) ⊗ (Lp ι).obj (lineSingle L' hL'))⟦(2 : ℤ)⟧ ⟶
        ((Lp π).obj ((Rp i).obj (singleQuasiCoherentDegreeZero G)))⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (quasiCoherentDerivedCategory H) := by
  subst hπ
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace ϖ
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace i
  obtain ⟨N, ⟨e⟩, a, b, hT⟩ := exists_distinguished_unit_of_isEffectiveCartierDivisor ι
  let G₀ := singleQuasiCoherentDegreeZero G
  let K := (Rp j).obj ((Lp p).obj G₀)
  obtain ⟨n⟩ : Nonempty (N ≅ (Lp ϖ).obj (lineSingle ν' hν') ⊗ lineSingle L' hL') :=
    nonempty_iso_of_tensor_iso (β_ _ _ ≪≫ e) (whiskerRightIso k _ ≪≫
      tensorInverseIso (Functor.Monoidal.μIso (Lp ϖ) _ _ ≪≫ (Lp ϖ).mapIso eν ≪≫
        (Functor.Monoidal.εIso (Lp ϖ)).symm) eL)
  obtain ⟨C, q, d, hQ⟩ := distinguished_cocone_triangle ((adjQ ι).counit.app K)
  obtain ⟨l⟩ := nonempty_push_cone_counit (adjQ ι) hT hQ
  -- the third term, before the shift
  let T := (Rp j).obj ((Lp p).obj (G₀ ⊗ (Lp i).obj (lineSingle ν' hν'))) ⊗
    (Lp ι).obj (lineSingle L' hL')
  let t : (Lp ι).obj N ⊗ K ≅ T :=
    whiskerRightIso ((Lp ι).mapIso n ≪≫ (Functor.Monoidal.μIso (Lp ι) _ _).symm) K ≪≫
      β_ _ _ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (pushTensorIso (adjQ j) _ _ ≪≫
        (Rp j).mapIso (whiskerLeftIso _ ((quasiCoherentDerivedPullbackCompIso j ι).app _ ≪≫
          (pullbackSquareIso sq.w).app _) ≪≫ Functor.Monoidal.μIso (Lp p) _ _)) _
  obtain ⟨Y, hY, ⟨y⟩⟩ := exists_iso_single_push_pull_tensor (ι := ι) (i := i) (j := j) (p := p)
    hν' hL' G
  obtain ⟨c⟩ := nonempty_iso_single_shift_of_pushforward_iso ι (K := C) (M := Y) (n := 2)
    (l ≪≫ (shiftFunctor _ (2 : ℤ)).mapIso ((Rp ι).mapIso (t ≪≫ y)) ≪≫
      (((Rp ι).commShiftIso (2 : ℤ)).app _).symm)
  let w : (Lp ι).obj ((Rp ι).obj K) ≅ (Lp (ι ≫ ϖ)).obj ((Rp i).obj G₀) :=
    (Lp ι).mapIso ((pushforwardCompIso j ι).app _ ≪≫ ((torIndependentBaseChangeIso sq.flip
      (torIndependent_of_flat_right i ϖ)).app G₀).symm) ≪≫
        (quasiCoherentDerivedPullbackCompIso ι ϖ).app _
  exact exists_distinguished_of_iso hQ w (c ≪≫ (shiftFunctor _ (2 : ℤ)).mapIso y.symm)

end Rotation

end DCAG.Duality
