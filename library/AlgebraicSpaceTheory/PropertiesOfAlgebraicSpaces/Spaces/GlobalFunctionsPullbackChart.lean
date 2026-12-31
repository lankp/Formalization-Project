/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GlobalSectionsRingHomSiteSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsRingHomComposition
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsRingHomSections
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors

/-!
# The pullback of global functions on étale charts

Let $f \colon X \to Y$ be a morphism of algebraic spaces and $a$ a global function on $Y$. For étale
charts $U$ of $X$ and $V$ of $Y$ with a morphism $U \to V$ over $f$, the restriction of $f^*a$ to
$U$ is the pullback of $a|_V$.

## Main results

* `AlgebraicGeometry.Space.globalSectionsRingHomSite_val_chartDiagram`: this formula.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.RingedToposModules (fSharpSet)

noncomputable section

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- For a global function $a$ on $Y$, the section $a$ of $\mathcal O_Y$ composed with $\mathcal O_Y
\to f_*\mathcal O_X$ is the direct image of the section $f^*a$ of $\mathcal O_X$. -/
theorem ringSectionHom_comp_structureSharpSet (f : X ⟶ Y)
    (a : RingCat.sectionsSubring (structureRingSheaf B S hS Y).obj)
    (α : ⊤_ (Sheaf (SmallEtale.topology B S hS Y.1) (Type u)) ⟶
      (smallEtaleDirectImage B S hS f).obj
        (⊤_ (Sheaf (SmallEtale.topology B S hS X.1) (Type u)))) :
    Sheaf.ringSectionHom (structureRingSheaf B S hS Y) a ≫ structureSharpSet B S hS f =
      α ≫ (smallEtaleDirectImage B S hS f).map
        (Sheaf.ringSectionHom (structureRingSheaf B S hS X)
          (globalSectionsRingHomSite B S hS f a)) :=
  (congrArg (fun m ↦ Sheaf.ringSectionHom (structureRingSheaf B S hS Y) a ≫ m)
      (fSharpSet_smallEtaleRingedToposModulesHom B S hS f)).symm.trans
    (DCAG.Cohomology.SiteModules.ringSectionHom_comp_fSharpSet
      (smallEtaleRingedToposModulesHom B S hS f) a α)

/-- For a global function $a$ on $Y$ and an étale chart $U$ of $X$ over $X \times_Y V$, the
restriction of $f^*a$ to $U$ is the pullback of $a|_V$. -/
theorem globalSectionsRingHomSite_val_chartPullback (f : X ⟶ Y)
    (a : RingCat.sectionsSubring (structureRingSheaf B S hS Y).obj)
    (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op) :
    (globalSectionsRingHomSite B S hS f a).1 j.right =
      chartPullback B S hS f V j (a.1 (op V)) := by
  have key := congrArg
    (fun m : ⊤_ (Sheaf (SmallEtale.topology B S hS Y.1) (Type u)) ⟶
        (smallEtaleDirectImage B S hS f).obj (structureSetSheaf B S hS X) ↦
      (moduleChartProjection B S hS f V j).app (structureSetSheaf B S hS X)
        (m.hom.app (op V)
          (Sheaf.terminalSheafSection (SmallEtale.topology B S hS Y.1) (op V))))
    (ringSectionHom_comp_structureSharpSet B S hS f a
      (((smallEtaleRingedToposModulesHom B S hS f).toToposHom.pushforwardTerminalHomEquiv
        (⊤_ (Sheaf (SmallEtale.topology B S hS X.1) (Type u)))).symm (𝟙 _)))
  refine Eq.trans ?_ (Eq.trans key.symm
    (moduleChartProjection_app_structureSharp B S hS f V j (a.1 (op V))))
  exact (NatTrans.naturality_apply (moduleChartProjection B S hS f V j)
    (Sheaf.ringSectionHom (structureRingSheaf B S hS X)
      (globalSectionsRingHomSite B S hS f a)) _).symm

/-- For a global function $a$ on $Y$ and étale charts $U \to V$ over $f$, the restriction of $f^*a$
to $U$ is the pullback of $a|_V$. -/
theorem globalSectionsRingHomSite_val_chartDiagram (f : X ⟶ Y)
    (a : RingCat.sectionsSubring (structureRingSheaf B S hS Y).obj)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    (globalSectionsRingHomSite B S hS f a).1 (op d.U) =
      chartDiagramPullback B S hS f d (a.1 (op d.V)) :=
  (globalSectionsRingHomSite_val_chartPullback B S hS f a d.V
      (indexOfChartDiagram B S hS f d)).trans
    (chartPullback_indexOfChartDiagram B S hS f d (a.1 (op d.V)))

end AlgebraicGeometry.Space

end
