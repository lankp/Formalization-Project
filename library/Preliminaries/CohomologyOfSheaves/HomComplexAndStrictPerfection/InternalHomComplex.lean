/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/HomComplexAndStrictPerfection/
InternalHomComplexQuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Preliminaries.CohomologyOfSheaves.InternalHom.Defs
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexFunctoriality
public import Preliminaries.Tags.StacksAttribute

/-!
# The internal Hom complex on a ringed space

A space with a sheaf of commutative rings is a ringed site, and the internal Hom complex of two
complexes of modules on the space is that on the site.

## Main definitions

* `DCAG.SheafOfModules.ringedSite`: the ringed site of a sheaf of commutative rings on a space.
* `DCAG.SheafOfModules.sheafHomComplexConstruction`: the internal Hom complex as a bifunctor.
* `DCAG.SheafOfModules.sheafHomComplex`: the internal Hom complex
  $\mathcal{H}om^\bullet(K, I)$ of two complexes.
* `DCAG.SheafOfModules.sheafHomComplexMap`: the map induced by a morphism in each variable.

## References

* [Stacks Project, Tag 0A8K](https://stacks.math.columbia.edu/tag/0A8K)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

namespace DCAG.SheafOfModules

universe u

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)

/-- The ringed site of the open sets of $X$ with the given sheaf of commutative rings.  It is
reducible because the results for ringed sites are used for ringed spaces without a comparison. -/
abbrev ringedSite : RingedSite.{u, u, u} where
  C := Opens X
  J := Opens.grothendieckTopology X
  O := Rc

/-- An internal Hom complex on the ringed site of $X$ is one on the ringed space $X$. -/
def ofSite (K I : CochainComplex (StructureSheafModules Rc) ℤ)
    (H : RingedSite.SheafHomComplex (ringedSite Rc) K I) : SheafHomComplex Rc K I where
  obj := H.obj
  sectionsIso := H.sectionsIso
  restrict_natural := by
    intro U V hVU n p q hpq s W hWV x
    exact H.restrict_natural (homOfLE hVU) n p q hpq s (homOfLE hWV) x
  smul_natural := by
    intro U r n p q hpq s W hWU x
    exact H.smul_natural U r n p q hpq s (homOfLE hWU) x

/-- The internal Hom complex of complexes of modules on a ringed space, as a bifunctor. -/
def sheafHomComplexConstruction : SheafHomComplexConstruction Rc where
  complex K I := ofSite Rc K I (RingedSite.sheafHomComplex (ringedSite Rc) K I)
  map {_ _ _ _} g f := RingedSite.homMap (ringedSite Rc) g f
  map_isInduced g f U n p q hpq s :=
    RingedSite.sectionsIso_homMap_v (ringedSite Rc) g f U n p q hpq s
  map_id K I := RingedSite.homMap_id (ringedSite Rc) K I
  map_comp g₁ g₂ f₁ f₂ := RingedSite.homMap_comp (ringedSite Rc) g₁ g₂ f₁ f₂

/-- The internal Hom complex $\mathcal{H}om^\bullet(K, I)$ of two complexes of modules.  Its
sections in degree $n$ over an open set $U$ are the families of maps $K^p|_U \to I^{p + n}|_U$, and
its differential is $d(f) = d_I f - (-1)^n f d_K$.  It is reducible so that the fields of the
construction reduce. -/
@[stacks 0A8K]
abbrev sheafHomComplex (K I : CochainComplex (StructureSheafModules Rc) ℤ) :
    SheafHomComplex Rc K I :=
  (sheafHomComplexConstruction Rc).complex K I

/-- The map $\mathcal{H}om^\bullet(K, I') \to \mathcal{H}om^\bullet(K', I)$ induced by
$g : K' \to K$ and $f : I' \to I$, reducible as `sheafHomComplex` is. -/
abbrev sheafHomComplexMap
    {K K' I I' : CochainComplex (StructureSheafModules Rc) ℤ} (g : K' ⟶ K) (f : I' ⟶ I) :
    (sheafHomComplex Rc K I').obj ⟶ (sheafHomComplex Rc K' I).obj :=
  (sheafHomComplexConstruction Rc).map g f

/-- On sections over an open set the map induced by $g$ and $f$ is $z \mapsto f z g$. -/
theorem sheafHomComplexMap_isInduced
    {K K' I I' : CochainComplex (StructureSheafModules Rc) ℤ} (g : K' ⟶ K) (f : I' ⟶ I) :
    SheafHomComplex.IsInducedMap Rc g f (sheafHomComplex Rc K I')
      (sheafHomComplex Rc K' I) (sheafHomComplexMap Rc g f) :=
  (sheafHomComplexConstruction Rc).map_isInduced g f

end DCAG.SheafOfModules

end
