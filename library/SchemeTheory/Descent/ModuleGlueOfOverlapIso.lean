/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ModuleGlueOfOverlapIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.SheavesOnSpaces.Sheaves.Modules.ModuleGlueing.Basic
public import SchemeTheory.Descent.ZariskiModuleChartComparison

/-!
# Gluing data of modules from isomorphisms over the overlaps

Let `f i : Y i ⟶ S` be a family of open immersions with a sheaf of modules on each `Y i`.  A family
of isomorphisms of the pushforwards of these modules over the pairwise overlaps of the images, which
satisfies the cocycle condition on sections, is a gluing datum.

## Main definitions

* `DCAG.SheafOfModules.chartOverlap`: the overlap of the images of two members of the family.
* `DCAG.SheafOfModules.pushforwardChart`: the pushforward of the `i`-th module to `S`.
* `DCAG.SheafOfModules.ModulesGlueData.ofOverlapIso`: the gluing datum of a family of isomorphisms.
* `DCAG.SheafOfModules.restrictPushforwardIso`: the restriction of `f_* N` along `a ≫ f` is the
  restriction of `N` along `a`.

## References

* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

variable {S : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ S)
  [∀ i, IsOpenImmersion (f i)]

/-- The overlap of the images of the `i`-th and the `j`-th member, as an open of the base. -/
abbrev chartOverlap (i j : ι) : S.Opens := (f i).opensRange ⊓ (f j).opensRange

variable (mod : ∀ i, (Y i).Modules)

/-- The pushforward of the `i`-th module to the base. Its sections over an open `V` are
`DCAG.SheafOfModules.openSections (f i) (mod i) V`. -/
abbrev pushforwardChart (i : ι) : S.Modules := (Scheme.Modules.pushforward (f i)).obj (mod i)

namespace ModulesGlueData

/-- The gluing datum given by isomorphisms of the pushforwards of the modules `mod i` over the
pairwise overlaps which satisfy the cocycle condition on the sections over every open contained
in three images. -/
def ofOverlapIso
    (e : ∀ i j : ι, Scheme.Modules.restrict (pushforwardChart f mod i) (chartOverlap f i j).ι ≅
      Scheme.Modules.restrict (pushforwardChart f mod j) (chartOverlap f i j).ι)
    (he : ∀ (i j k : ι) (V : S.Opens) (hi : V ≤ (f i).opensRange)
      (hj : V ≤ (f j).opensRange) (hk : V ≤ (f k).opensRange)
      (s : ToType (openSections (f i) (mod i) V)),
        localAppFun (e j k).hom V (le_inf hj hk)
            (localAppFun (e i j).hom V (le_inf hi hj) s) =
          localAppFun (e i k).hom V (le_inf hi hk) s) :
    ModulesGlueData S f where
  mod := mod
  trans := fun i j {V} hi hj ↦ localAppEquiv (e i j) V (le_inf hi hj)
  trans_map := fun i j {_V _W} hi hj hWV s ↦
    (localAppFun_naturality (e i j).hom (le_inf hi hj)
      (le_inf (hWV.trans hi) (hWV.trans hj)) (homOfLE hWV) s).symm
  trans_trans := fun i j k {V} hi hj hk s ↦ he i j k V hi hj hk s

/-- The transitions of `ofOverlapIso` are the maps of sections of the given isomorphisms. -/
theorem ofOverlapIso_trans
    (e : ∀ i j : ι, Scheme.Modules.restrict (pushforwardChart f mod i) (chartOverlap f i j).ι ≅
      Scheme.Modules.restrict (pushforwardChart f mod j) (chartOverlap f i j).ι)
    (he : ∀ (i j k : ι) (V : S.Opens) (hi : V ≤ (f i).opensRange)
      (hj : V ≤ (f j).opensRange) (hk : V ≤ (f k).opensRange)
      (s : ToType (openSections (f i) (mod i) V)),
        localAppFun (e j k).hom V (le_inf hj hk)
            (localAppFun (e i j).hom V (le_inf hi hj) s) =
          localAppFun (e i k).hom V (le_inf hi hk) s)
    (i j : ι) {V : S.Opens} (hi : V ≤ (f i).opensRange) (hj : V ≤ (f j).opensRange)
    (s : ToType (openSections (f i) (mod i) V)) :
    (ofOverlapIso f mod e he).trans i j hi hj s =
      localAppFun (e i j).hom V (le_inf hi hj) s := rfl

/-- The modules of `ofOverlapIso` are the given ones. -/
@[simp] theorem ofOverlapIso_mod
    (e : ∀ i j : ι, Scheme.Modules.restrict (pushforwardChart f mod i) (chartOverlap f i j).ι ≅
      Scheme.Modules.restrict (pushforwardChart f mod j) (chartOverlap f i j).ι)
    (he : ∀ (i j k : ι) (V : S.Opens) (hi : V ≤ (f i).opensRange)
      (hj : V ≤ (f j).opensRange) (hk : V ≤ (f k).opensRange)
      (s : ToType (openSections (f i) (mod i) V)),
        localAppFun (e j k).hom V (le_inf hj hk)
            (localAppFun (e i j).hom V (le_inf hi hj) s) =
          localAppFun (e i k).hom V (le_inf hi hk) s) :
    (ofOverlapIso f mod e he).mod = mod := rfl

end ModulesGlueData

/-! ### The restriction of a pushforward -/

/-- For open immersions `f : Y ⟶ S` and `a : Z ⟶ Y`, the restriction along `a ≫ f` of the
pushforward of a module `N` along `f` is the restriction of `N` along `a`. -/
def restrictPushforwardIso {S Y Z : Scheme.{u}} (f : Y ⟶ S) [IsOpenImmersion f] (a : Z ⟶ Y)
    [IsOpenImmersion a] {c : Z ⟶ S} [IsOpenImmersion c] (h : a ≫ f = c) (N : Y.Modules) :
    Scheme.Modules.restrict ((Scheme.Modules.pushforward f).obj N) c ≅
      Scheme.Modules.restrict N a :=
  ((Scheme.Modules.restrictFunctorCongr h).app _).symm ≪≫
    (Scheme.Modules.restrictFunctorComp a f).app _ ≪≫
      (Scheme.Modules.restrictFunctor a).mapIso
        ((Scheme.Modules.restrictFunctorAdjCounitIso f).app N)

end DCAG.SheafOfModules

end
