/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/UniformVanishing/SheafComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CohomologyPresheafLocallyZero
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonDef
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import Mathlib.Topology.Sheaves.MayerVietoris

/-!
# Two vanishing statements for the cohomology of abelian sheaves

The cohomology $H^n(U, \mathcal G)$ of an abelian sheaf is Mathlib's `Sheaf.H'`, a group of
extensions. It vanishes for $U = \emptyset$, and the Mayer--Vietoris sequence gives a vanishing
statement for $U \cup V$.  For $n > 0$ the cohomology of an $\mathcal O_X$-module, as a derived
functor on modules, is the cohomology of the underlying abelian sheaf.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.hgroupIsoSheafCohomology`: the comparison for $\mathcal
  O_X$-modules in positive degree.

## Main results

* `DCAG.Cohomology.UniformVanishing.isZero_sheafCohomology_bot`: $H^n(\emptyset, \mathcal G) = 0$.
* `DCAG.Cohomology.UniformVanishing.isZero_sheafCohomology_sup`: if $H^{n+1}(U, \mathcal G)$,
  $H^{n+1}(V, \mathcal G)$ and $H^n(U \cap V, \mathcal G)$ vanish, then so does
  $H^{n+1}(U \cup V, \mathcal G)$.

## References

* [Stacks Project, Tag 01EB](https://stacks.math.columbia.edu/tag/01EB)
* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- The abelian sheaf underlying a module on a scheme.  It is an abbreviation, so that the lemmas
for `SheafOfModules.toSheaf` apply. -/
abbrev Scheme.Modules.toAbelianSheaf (F : X.Modules) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  (SheafOfModules.toSheaf X.ringCatSheaf).obj F

/-- For an $\mathcal O_X$-module $\mathcal F$ and $n \geq 0$, the group $H^{n+1}(U, \mathcal F)$,
the derived functor of sections on $\mathcal O_X$-modules, is the cohomology of the abelian sheaf
underlying $\mathcal F$. -/
def Scheme.Modules.hgroupIsoSheafCohomology (F : X.Modules) (U : X.Opens) (n : ℕ) :
    Hgroup X.ringCatSheaf U (n + 1) F ≅ Sheaf.H' F.toAbelianSheaf (n + 1) U :=
  ((ModuleSheafCohomology.sectionsComparisonIso (Opens.grothendieckTopology X)
      X.ringCatSheaf U (n + 1)).app F) ≪≫
    ((Functor.isoWhiskerLeft (SheafOfModules.toSheaf X.ringCatSheaf)
      (ModuleSheafCohomology.rightDerivedIso
          (ModuleSheafCohomology.evaluationRepresentation
            (Opens.grothendieckTopology X) U) (n + 1) ≪≫
        ModuleSheafCohomology.rightDerivedCoyonedaSuccIso _ n)).app F)

end AlgebraicGeometry

namespace DCAG.Cohomology.UniformVanishing

variable {T : Type u} [TopologicalSpace T]
  [HasSheafify (Opens.grothendieckTopology T) AddCommGrpCat.{u}]

/-- The free abelian sheaf on the empty open set is zero. -/
theorem isZero_freeYonedaSheaf_bot :
    IsZero (DCAG.Cohomology.Locality.freeYonedaSheaf
      (J := Opens.grothendieckTopology T) (⊥ : Opens T)) := by
  set J := Opens.grothendieckTopology T
  have hbot : (⊥ : Sieve (⊥ : Opens T)) ∈ J (⊥ : Opens T) :=
    (Opens.mem_grothendieckTopology (T := T) (U := ⊥) (S := ⊥)).2 (by simp)
  have hsections (G : Sheaf J AddCommGrpCat.{u}) :
      Subsingleton (G.obj.obj (op (⊥ : Opens T))) :=
    AddCommGrpCat.subsingleton_of_isZero
      (Sheaf.isTerminalOfBotCover G (⊥ : Opens T) hbot).isZero
  refine IsInitial.isZero (IsInitial.ofUnique _ (h := fun G ↦ ?_))
  exact
    { default := ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ G).symm
        (DCAG.Cohomology.Locality.repEquiv (⊥ : Opens T) G.obj |>.symm 0)
      uniq := fun f ↦
        (((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ G).trans
            (DCAG.Cohomology.Locality.repEquiv (⊥ : Opens T) G.obj)).injective
          ((hsections G).elim _ _) }

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})]

/-- $H^p(\emptyset, \mathcal G) = 0$ for every $p$. -/
theorem isZero_sheafCohomology_bot
    (G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) (p : ℕ) :
    IsZero (Sheaf.H' G p (⊥ : Opens T)) := by
  have hP := isZero_freeYonedaSheaf_bot (T := T)
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  change Subsingleton (Ext.{u} (DCAG.Cohomology.Locality.freeYonedaSheaf
    (J := Opens.grothendieckTopology T) (⊥ : Opens T)) G p)
  cases p with
  | zero =>
    have : Subsingleton (DCAG.Cohomology.Locality.freeYonedaSheaf
        (J := Opens.grothendieckTopology T) (⊥ : Opens T) ⟶ G) :=
      ⟨hP.eq_of_src⟩
    exact (Equiv.subsingleton_congr Ext.addEquiv₀.toEquiv).2 inferInstance
  | succ p =>
    have : Projective (DCAG.Cohomology.Locality.freeYonedaSheaf
      (J := Opens.grothendieckTopology T) (⊥ : Opens T)) := hP.projective
    exact subsingleton_of_forall_eq 0 Ext.eq_zero_of_projective

/-- If $H^{n+1}(U, \mathcal G) = 0$, $H^{n+1}(V, \mathcal G) = 0$ and $H^n(U \cap V, \mathcal G) =
0$, then $H^{n+1}(U \cup V, \mathcal G) = 0$. -/
theorem isZero_sheafCohomology_sup
    (G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) (U V : Opens T) (n : ℕ)
    (hU : IsZero (Sheaf.H' G (n + 1) U)) (hV : IsZero (Sheaf.H' G (n + 1) V))
    (hUV : IsZero (Sheaf.H' G n (U ⊓ V))) :
    IsZero (Sheaf.H' G (n + 1) (U ⊔ V)) := by
  set S := Opens.mayerVietorisSquare U V
  have hseq := S.sequence_exact G n (n + 1) rfl
  have hg : (hseq.sc 2).g = 0 := by
    have h₂ : (G.cohomologyPresheaf (n + 1)).map S.f₂₄.op = 0 := hU.eq_of_tgt _ _
    have h₃ : (G.cohomologyPresheaf (n + 1)).map S.f₃₄.op = 0 := hV.eq_of_tgt _ _
    change biprod.lift ((G.cohomologyPresheaf (n + 1)).map S.f₂₄.op)
      ((G.cohomologyPresheaf (n + 1)).map S.f₃₄.op) = 0
    rw [h₂, h₃]
    apply biprod.hom_ext <;> simp
  exact (hseq.exact 2).isZero_X₂ (hUV.eq_of_src _ _) hg

end DCAG.Cohomology.UniformVanishing

end
