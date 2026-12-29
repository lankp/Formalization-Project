/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ConormalSequenceKernelIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ConormalAlgebraFunctorial
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleGradedAlgebraPullbackComp
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ConormalAlgebraAmbient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionStructureMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforward
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartDiagramCover
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.EtaleIdealSheafRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleUnitCompJoin
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Limits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentAdicPullback

/-!
# The conormal sequence of a morphism followed by a closed immersion

Let `i : Z ⟶ Y` be a morphism and `c : Y ⟶ U` a closed immersion of algebraic spaces over a scheme
`S` contained in a big fppf site `B`.  Write `Ker(f^♯) ⊆ 𝒪` for the kernel ideal sheaf of the
structure map of a morphism `f` (`AlgebraicGeometry.Space.kernelIdealSheaf`), and
`𝒞_f = f^*Ker(f^♯)` for the degree-one piece of its conormal algebra.  The sequence

`i^*𝒞_{Y/U} ⟶ 𝒞_{Z/U} ⟶ 𝒞_{Z/Y} ⟶ 0`,

that is `i^*c^*Ker(c^♯) ⟶ (i ≫ c)^*Ker((i ≫ c)^♯) ⟶ i^*Ker(i^♯) ⟶ 0`, is exact.  It is the
inverse image along `i` of the sequence of `𝒪_Y`-modules

`c^*Ker(c^♯) ⟶ c^*Ker((i ≫ c)^♯) ⟶ Ker(i^♯) ⟶ 0`,

which is the inverse image along `c` of the short exact sequence of `𝒪_U`-modules

`0 ⟶ Ker(c^♯) ⟶ Ker((i ≫ c)^♯) ⟶ c_*Ker(i^♯) ⟶ 0`

followed by the counit `c^*c_*Ker(i^♯) ⟶ Ker(i^♯)`.

## Main results

* `AlgebraicGeometry.Space.kernelIdealSheafShortComplex_exact` and
  `AlgebraicGeometry.Space.epi_kernelIdealSheafPushforwardMap`: the sequence on `U`.

## References

* [Stacks Project, Tag 06BD](https://stacks.math.columbia.edu/tag/06BD)
* [Stacks Project, Tag 04CP](https://stacks.math.columbia.edu/tag/04CP)
* [Stacks Project, Tag 04CJ](https://stacks.math.columbia.edu/tag/04CJ)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 09RS](https://stacks.math.columbia.edu/tag/09RS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] preservesZeroMorphisms_modulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z Y U : AlgebraicSpaces B S hS}

/-- The degree-one kernel ideal sheaf of a morphism, as an `𝒪`-module of the target. -/
noncomputable abbrev kerIdealOneModule {Y' X' : AlgebraicSpaces B S hS} (f : Y' ⟶ X') :
    Modules.{u, u} B S hS X'.1 X'.2 :=
  (kernelIdealSheafZPow B S hS f 1).toSheafOfModules

/-- Membership in the first power of the kernel ideal sheaf is membership in the kernel ideal
sheaf. -/
theorem mem_kernelIdealSheafZPow_one_iff {Y' X' : AlgebraicSpaces B S hS} (f : Y' ⟶ X')
    (V : (SmallEtale B S hS X'.1)ᵒᵖ) (a : ToType ((structureRingSheaf B S hS X').obj.obj V)) :
    a ∈ (kernelIdealSheafZPow B S hS f 1).obj V ↔ a ∈ (kernelIdealSheaf B S hS f).obj V := by
  rw [kernelIdealSheafZPow_one]

section Pushforward

variable (i : Z ⟶ Y) (c : Y ⟶ U)

/-- The map `Ker((i ≫ c)^♯) ⟶ c_*Ker(i^♯)`: the transpose, under the chartwise universal property
of the direct image, of pullback of regular functions along `c`. -/
noncomputable def kernelIdealSheafPushforwardMap :
    kerIdealOneModule B S hS (i ≫ c) ⟶
      (modulePushforward B S hS c).obj (kerIdealOneModule B S hS i) :=
  moduleFMapHom B S hS c _ _ (kernelIdealSheafZPowFMap B S hS i c 1)

/-- The chart projections of the map into the direct image are pullback of regular functions
along the induced morphisms of charts. -/
theorem moduleChartProjection_kernelIdealSheafPushforwardMap (V : SmallEtale B S hS U.1)
    (j : StructuredArrow (op (chartBaseChange B S hS c V)) (comparisonFunctor B S hS Y).op)
    (x : (kerIdealOneModule B S hS (i ≫ c)).val.obj (op V)) :
    (moduleChartProjection B S hS c V j).app
        (moduleSetSheaf B S hS Y (kerIdealOneModule B S hS i))
        ((kernelIdealSheafPushforwardMap B S hS i c).val.app (op V) x) =
      (kernelIdealSheafZPowFMap B S hS i c 1).app (chartDiagramOfIndex B S hS c V j) x :=
  moduleChartProjection_app_moduleFMapSection B S hS c _ _ _ V j x

/-- The kernel of the map into the direct image is `Ker(c^♯)`: a section of `Ker((i ≫ c)^♯)` is
sent to zero exactly when it is killed by `c^♯`. -/
theorem kernelIdealSheafPushforwardMap_app_eq_zero_iff (V : SmallEtale B S hS U.1)
    (x : (kerIdealOneModule B S hS (i ≫ c)).val.obj (op V)) :
    (kernelIdealSheafPushforwardMap B S hS i c).val.app (op V) x = 0 ↔
      x.1 ∈ (kernelIdealSheaf B S hS c).obj (op V) := by
  have hq0 : (kernelIdealSheafPushforwardMap B S hS i c).val.app (op V) 0 = 0 := map_zero _
  have hproj : ∀ (j : StructuredArrow (op (chartBaseChange B S hS c V))
      (comparisonFunctor B S hS Y).op)
      (y : (kerIdealOneModule B S hS (i ≫ c)).val.obj (op V)),
      ((moduleChartProjection B S hS c V j).app
        (moduleSetSheaf B S hS Y (kerIdealOneModule B S hS i))
        ((kernelIdealSheafPushforwardMap B S hS i c).val.app (op V) y)).1 =
        chartPullbackRingHom B S hS c V j y.1 := fun j y =>
    (congrArg Subtype.val
      (moduleChartProjection_kernelIdealSheafPushforwardMap B S hS i c V j y)).trans rfl
  refine ⟨fun h ↦ (mem_ker_structureSharp_iff B S hS c V x.1).2 fun j ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (fun z => ((moduleChartProjection B S hS c V j).app
      (moduleSetSheaf B S hS Y (kerIdealOneModule B S hS i)) z).1)
      (h.trans hq0.symm)
    rw [hproj, hproj] at h'
    exact RingHom.mem_ker.2 (h'.trans (map_zero (chartPullbackRingHom B S hS c V j)))
  · refine Eq.trans ?_ hq0
    refine moduleChartProjection_ext B S hS c V _ fun j => Subtype.ext ?_
    rw [hproj, hproj]
    exact ((mem_ker_structureSharp_iff B S hS c V x.1).1 h j).trans (map_zero _).symm

/-- The chart projections of the direct image of an inclusion of a sheaf of ideals are the
underlying sections of the chart projections. -/
theorem moduleChartProjection_modulePushforward_map_ι
    (N : (SheafOfModules.unit (structureRingSheaf B S hS Y)).Submodule) (V : SmallEtale B S hS U.1)
    (j : StructuredArrow (op (chartBaseChange B S hS c V)) (comparisonFunctor B S hS Y).op)
    (x : ((modulePushforward B S hS c).obj N.toSheafOfModules).val.obj (op V)) :
    (moduleChartProjection B S hS c V j).app (structureSetSheaf B S hS Y)
      (((modulePushforward B S hS c).map N.ι).val.app (op V) x) =
    ((moduleChartProjection B S hS c V j).app
      (moduleSetSheaf B S hS Y N.toSheafOfModules) x).1 := by
  have h := ConcreteCategory.congr_hom
    ((moduleChartProjection B S hS c V j).naturality
      ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map N.ι)) x
  exact h

/-- The map `Ker((i ≫ c)^♯) ⟶ c_*Ker(i^♯)` is surjective when `c` is a closed immersion. -/
theorem epi_kernelIdealSheafPushforwardMap (hc : IsClosedImmersion B S hS c.hom) :
    Epi (kernelIdealSheafPushforwardMap B S hS i c) := by
  refine DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _ ⟨fun {V} t => ?_⟩
  let N := kernelIdealSheafZPow B S hS i 1
  let T : ToType ((structureRingSheafDirectImage B S hS c).obj.obj (op V)) :=
    ((modulePushforward B S hS c).map N.ι).val.app (op V) t
  have hsurj : Sheaf.IsLocallySurjective (structureSharp B S hS c) :=
    isLocallySurjective_structureSharp B S hS c hc
  refine (SmallEtale.topology B S hS U.1).superset_covering ?_
    (Presheaf.imageSieve_mem (SmallEtale.topology B S hS U.1) (structureSharp B S hS c).hom T)
  rintro W m ⟨s, hs⟩
  let tW : ((modulePushforward B S hS c).obj N.toSheafOfModules).val.obj (op W) :=
    ((modulePushforward B S hS c).obj N.toSheafOfModules).val.map m.op t
  have hE1 : ∀ (j : StructuredArrow (op (chartBaseChange B S hS c W))
      (comparisonFunctor B S hS Y).op),
      chartPullbackRingHom B S hS c W j s =
        ((moduleChartProjection B S hS c W j).app
          (moduleSetSheaf B S hS Y N.toSheafOfModules) tW).1 := fun j => by
    have h1 := moduleChartProjection_app_structureSharp B S hS c W j s
    have h2 : ((modulePushforward B S hS c).map N.ι).val.app (op W) tW =
        (structureRingSheafDirectImage B S hS c).obj.map m.op T :=
      PresheafOfModules.naturality_apply ((modulePushforward B S hS c).map N.ι).val m.op t
    rw [← moduleChartProjection_modulePushforward_map_ι B S hS c N W j tW, h2]
    exact h1.symm.trans (congrArg _ hs)
  have hmem : s ∈ (kernelIdealSheaf B S hS (i ≫ c)).obj (op W) := by
    refine (mem_ker_structureSharp_iff B S hS (i ≫ c) W s).2 fun k => ?_
    have hg' : ((unop k.right).1.hom ≫ i.hom) ≫ c.hom =
        yoneda.map (chartBaseChangeMap B S hS (i ≫ c) W k) ≫ W.1.hom :=
      (Category.assoc _ _ _).trans (chartDiagramOfIndex B S hS (i ≫ c) W k).comm
    obtain ⟨ℓ, hℓsnd, hℓfst⟩ : ∃ ℓ : (unop k.right).1.left ⟶ hc.rep.pullback W.1.hom,
        ℓ ≫ hc.rep.snd W.1.hom = chartBaseChangeMap B S hS (i ≫ c) W k ∧
          yoneda.map ℓ ≫ hc.rep.fst W.1.hom = (unop k.right).1.hom ≫ i.hom :=
      ⟨_, hc.rep.lift_snd _ _ hg', hc.rep.lift_fst _ _ hg'⟩
    have hj₀ := chartBaseChangeMap_chartBaseChangeArrow B S hS c hc.rep W
    have hK : chartPullbackRingHom B S hS c W (chartBaseChangeArrow B S hS c hc.rep W) s ∈
        (kernelIdealSheaf B S hS i).obj (op ((smallBaseChange B S hS c hc.rep).obj W)) := by
      rw [hE1]
      exact (mem_kernelIdealSheafZPow_one_iff B S hS i _ _).1 (Subtype.prop _)
    have hkill := kernelIdealSheaf_le_ker_of_lift B S hS i
      ((smallBaseChange B S hS c hc.rep).obj W) _ (unop k.right).1.hom hℓfst hK
    have hkill' : (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map ℓ).op).hom
        (chartPullbackRingHom B S hS c W (chartBaseChangeArrow B S hS c hc.rep W) s) = 0 := hkill
    refine RingHom.mem_ker.2 (Eq.trans ?_ hkill')
    rw [chartPullbackRingHom, chartPullbackRingHom, hj₀, ← hℓsnd, Functor.map_comp, op_comp,
      Functor.map_comp]
    rfl
  have hmem' : s ∈ (kernelIdealSheafZPow B S hS (i ≫ c) 1).obj (op W) :=
    (mem_kernelIdealSheafZPow_one_iff B S hS (i ≫ c) _ _).2 hmem
  refine ⟨⟨s, hmem'⟩, ?_⟩
  refine moduleChartProjection_ext B S hS c W _ fun j => Subtype.ext ?_
  exact ((congrArg Subtype.val
    (moduleChartProjection_kernelIdealSheafPushforwardMap B S hS i c W j ⟨s, hmem'⟩)).trans
      rfl).trans (hE1 j)

end Pushforward

end AlgebraicGeometry.Space
