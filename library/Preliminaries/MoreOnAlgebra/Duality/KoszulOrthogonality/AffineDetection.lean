/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/KoszulOrthogonality/AffineDetection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import Preliminaries.MoreOnAlgebra.PowerLift.KoszulTorsion
import all Preliminaries.MoreOnAlgebra.PowerLift.KoszulTorsion

/-!
# Koszul complexes detect objects with torsion cohomology

Let `f₁, …, f_r` be elements of a commutative ring `A` and `N` an object of `D(A)` whose cohomology
is `f_i`-power torsion for all `i`. If there is no nonzero morphism `K(f)⟦-q⟧ ⟶ N` from the Koszul
complex, then `H^q(N) = 0`. If this holds for all `q`, then `N = 0`.

## Main definitions

* `DCAG.Koszul.Truncation.derivedKoszul`: the Koszul complex as an object of `D(A)`.

## Main results

* `DCAG.Koszul.Truncation.exists_derivedKoszul_snoc_triangle`: the distinguished triangle for a
  sequence with one more entry.
* `DCAG.Koszul.Truncation.isZero_homology_of_forall_hom_derivedKoszul_eq_zero`: the statement in one
  degree.
* `DCAG.Koszul.Truncation.isZero_of_forall_hom_derivedKoszul_eq_zero`: the statement in all degrees.

## Implementation notes

The derived category is the one with morphisms in the universe of `A`. The Koszul complex of a
sequence with one more entry as a mapping cone is a private statement of
`Preliminaries.MoreOnAlgebra.PowerLift.KoszulTorsion`, taken by `import all`.

## References

* [Stacks Project, Tag 09IR](https://stacks.math.columbia.edu/tag/09IR)
* [Stacks Project, Tag 0629](https://stacks.math.columbia.edu/tag/0629)
* [Stacks Project, Tag 08E3](https://stacks.math.columbia.edu/tag/08E3)
* [Stacks Project, Tag 0GEJ](https://stacks.math.columbia.edu/tag/0GEJ)
* [Stacks Project, Tag 0GEK](https://stacks.math.columbia.edu/tag/0GEK)
-/

attribute [local instance] ModuleCat.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated DCAG.Koszul.PowerLift

universe w u

namespace DCAG.Koszul.Truncation

variable {A : Type u} [CommRing A]

/-- The Koszul complex `K(f₁, …, f_r)` as an object of `D(A)`, in the degrees `-r, …, 0`. It is an
abbreviation, since it is the image of a complex. -/
abbrev derivedKoszul [HasDerivedCategory.{w} (ModuleCat.{u} A)] {r : ℕ} (f : Fin r → A) :
    DerivedCategory (ModuleCat.{u} A) :=
  DerivedCategory.Q.obj ((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat)

section Triangle

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- There is a distinguished triangle `K(f) ⟶ K(f) ⟶ K(f, a) ⟶ K(f)⟦1⟧` whose first morphism is the
multiplication by `a`. -/
theorem exists_derivedKoszul_snoc_triangle {r : ℕ} (f : Fin r → A) (a : A) :
    ∃ (b : derivedKoszul f ⟶ derivedKoszul (Fin.snoc f a))
      (c : derivedKoszul (Fin.snoc f a) ⟶ (derivedKoszul f)⟦(1 : ℤ)⟧),
      Triangle.mk (a • 𝟙 (derivedKoszul f)) b c ∈ distTriang _ := by
  obtain ⟨e⟩ := exists_iso_koszulCochain_snoc f a
  let T := DerivedCategory.Q.mapTriangle.obj
    (CochainComplex.mappingCone.triangle (a • 𝟙 (koszulCochain (A := A) f)))
  let eQ := DerivedCategory.Q.mapIso e.symm
  let T' : Triangle (DerivedCategory (ModuleCat.{u} A)) :=
    Triangle.mk T.mor₁ (T.mor₂ ≫ eQ.hom) (eQ.inv ≫ T.mor₃)
  have eT : T ≅ T' := Triangle.isoMk T T' (Iso.refl _) (Iso.refl _) eQ
    (by simp [T']) (by simp [T'])
    (by
      simp only [T', Triangle.mk_mor₃, Iso.refl_hom, CategoryTheory.Functor.map_id,
        Category.comp_id]
      exact (Iso.hom_inv_id_assoc eQ T.mor₃).symm)
  have hT' : T' ∈ distTriang _ := Pretriangulated.isomorphic_distinguished T
    (DerivedCategory.mappingCone_triangle_distinguished (a • 𝟙 (koszulCochain (A := A) f)))
    T' eT.symm
  obtain ⟨b, c, hbc⟩ : ∃ b c, Triangle.mk T.mor₁ b c ∈ distTriang _ := ⟨_, _, hT'⟩
  have hmor : T.mor₁ = a • 𝟙 (derivedKoszul f) := by
    exact (Functor.map_smul DerivedCategory.Q a (𝟙 (koszulCochain (A := A) f))).trans
      (congrArg (a • ·) (DerivedCategory.Q.map_id _))
  rw [hmor] at hbc
  exact ⟨b, c, hbc⟩

/-- If there is no nonzero morphism `K(f, a)⟦n⟧ ⟶ N`, then a morphism `s : K(f)⟦n⟧ ⟶ N` with
`a s = 0` is zero. -/
theorem eq_zero_of_smul_eq_zero_of_forall_hom_derivedKoszul_snoc_eq_zero {r : ℕ} (f : Fin r → A)
    (a : A) (N : DerivedCategory (ModuleCat.{u} A)) (n : ℤ)
    (h : ∀ g : (derivedKoszul (Fin.snoc f a))⟦n⟧ ⟶ N, g = 0)
    (s : (derivedKoszul f)⟦n⟧ ⟶ N) (hs : a • s = 0) :
    s = 0 := by
  obtain ⟨u, v, hT⟩ := exists_derivedKoszul_snoc_triangle f a
  have hcomp : ((CategoryTheory.shiftFunctor
      (Pretriangulated.Triangle (DerivedCategory (ModuleCat.{u} A))) n).obj
        (Pretriangulated.Triangle.mk (a • 𝟙 (derivedKoszul f)) u v)).mor₁ ≫ s = 0 := by
    change (n.negOnePow • ((a • 𝟙 (derivedKoszul f))⟦n⟧')) ≫ s = 0
    rw [Linear.units_smul_comp, Functor.Linear.map_smul, CategoryTheory.Functor.map_id,
      Linear.smul_comp, Category.id_comp, hs, smul_zero]
  obtain ⟨g, hg⟩ := Pretriangulated.Triangle.yoneda_exact₂ _
    (Pretriangulated.Triangle.shift_distinguished _ hT n) s hcomp
  rw [hg, h g]
  exact comp_zero

end Triangle

/-- Let the cohomology of `N` be `f_i`-power torsion for all `i`. If there is no nonzero morphism
`K(f)⟦n⟧ ⟶ N`, there is none from `A⟦n⟧`. -/
theorem forall_hom_single_shift_eq_zero_of_forall_hom_derivedKoszul_eq_zero :
    ∀ {r : ℕ} (f : Fin r → A) (N : DerivedCategory (ModuleCat.{u} A)),
      (∀ (i : Fin r) (m : ℤ)
        (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) m).obj N),
        ∃ k : ℕ, f i ^ k • x = 0) →
      ∀ n : ℤ, (∀ g : (derivedKoszul f)⟦n⟧ ⟶ N, g = 0) →
        ∀ t : ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
          (ModuleCat.of A A))⟦n⟧ ⟶ N, t = 0 := by
  intro r
  induction r with
  | zero =>
    intro f N _ n h t
    let eb := (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{u} A)) n).mapIso
      (KoszulTensorVanishing.koszulEmptyIsoSingle f)
    rw [← cancel_epi eb.hom, comp_zero]
    exact h _
  | succ r ih =>
    intro f N htor n h
    obtain ⟨f, a, rfl⟩ : ∃ (f' : Fin r → A) (a : A), Fin.snoc f' a = f :=
      ⟨Fin.init f, f (Fin.last r), Fin.snoc_init_self f⟩
    have hlast : ∀ (m : ℤ) (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) m).obj N),
        ∃ k : ℕ, a ^ k • x = 0 := fun m x ↦ by
      simpa only [Fin.snoc_last] using htor (Fin.last r) m x
    refine ih f N (fun i m x ↦ ?_) n (fun t ↦ ?_)
    · simpa only [Fin.snoc_castSucc] using htor i.castSucc m x
    · obtain ⟨k, hk⟩ := homPowerTorsion_koszulObj_shift a N r f n
        (fun j _ _ ↦ homPowerTorsion_singleRing a j N (hlast j)) t
      induction k generalizing t with
      | zero => exact (one_smul A t).symm.trans (by rwa [pow_zero] at hk)
      | succ k ihk =>
        exact ihk t (eq_zero_of_smul_eq_zero_of_forall_hom_derivedKoszul_snoc_eq_zero f a N n h
          (a ^ k • t) (by rwa [smul_smul, ← pow_succ']))

/-- Let the cohomology of `N` be `f_i`-power torsion for all `i`. If there is no nonzero morphism
`K(f)⟦-q⟧ ⟶ N`, then `H^q(N) = 0`. -/
theorem isZero_homology_of_forall_hom_derivedKoszul_eq_zero {r : ℕ} (f : Fin r → A)
    (N : DerivedCategory (ModuleCat.{u} A))
    (htor : ∀ (i : Fin r) (m : ℤ)
      (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) m).obj N),
      ∃ k : ℕ, f i ^ k • x = 0)
    (q : ℤ) (h : ∀ g : (derivedKoszul f)⟦-q⟧ ⟶ N, g = 0) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) q).obj N) :=
  DCAG.Duality.isZero_homology_of_forall_hom_single_shift_eq_zero (ModuleCat.of A A)
    (DCAG.Duality.isZero_of_forall_hom_unit_eq_zero A) N q
    (forall_hom_single_shift_eq_zero_of_forall_hom_derivedKoszul_eq_zero f N htor (-q) h)

/-- Let the cohomology of `N` be `f_i`-power torsion for all `i`. If there is no nonzero morphism to
`N` from a shift of `K(f)`, then `N = 0`. -/
theorem isZero_of_forall_hom_derivedKoszul_eq_zero {r : ℕ} (f : Fin r → A)
    (N : DerivedCategory (ModuleCat.{u} A))
    (htor : ∀ (i : Fin r) (m : ℤ)
      (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) m).obj N),
      ∃ k : ℕ, f i ^ k • x = 0)
    (h : ∀ (n : ℤ) (g : (derivedKoszul f)⟦n⟧ ⟶ N), g = 0) : IsZero N :=
  DCAG.Duality.isZero_of_forall_isZero_homology N fun q ↦
    isZero_homology_of_forall_hom_derivedKoszul_eq_zero f N htor q (h (-q))

end DCAG.Koszul.Truncation
