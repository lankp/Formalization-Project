/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormInvertible/Generators.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Geometry.RingedSpace.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact

/-!
# Local generators of a sheaf of modules

Let $L$ be a sheaf of modules on a ringed space $X$.  A section $s \in L(U)$ generates $L$ on $U$ if
$a \mapsto a s|_V$ is a bijection $\mathcal{O}_X(V) \to L(V)$ for every open set $V \subseteq U$.
Two generators on the same open set differ by a unique unit, and these units satisfy the cocycle
identity.

## Main definitions

* `DCAG.SheafOfModules.GeneratorSections`: the generators of $L$ on $U$.
* `DCAG.SheafOfModules.generatorRestrict`: the restriction of a generator.
* `DCAG.SheafOfModules.generatorMapIso`: the image of a generator under an isomorphism.
* `DCAG.SheafOfModules.generatorOfIso`: the generator given by an isomorphism
  $L \cong \mathcal{O}_X$.
* `DCAG.SheafOfModules.generatorRatio`, `DCAG.SheafOfModules.generatorRatioUnit`: the scalar $a$
  with $t = as$ for two generators $s$ and $t$, and the same as a unit.

## Main results

* `DCAG.SheafOfModules.isUnit_of_smul_eq_generator`: a scalar relating two generators is a unit.
* `DCAG.SheafOfModules.generatorRatioUnit_comp`: the cocycle identity.
* `DCAG.SheafOfModules.generatorRatioUnit_restrict`: the units commute with restriction.

## References

* [Stacks Project, Tag 09NU](https://stacks.math.columbia.edu/tag/09NU)
* [Stacks Project, Tag 0BCY](https://stacks.math.columbia.edu/tag/0BCY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u

namespace DCAG.SheafOfModules

variable {X : RingedSpace.{u, u}}

/-- The sections $s \in L(U)$ such that $a \mapsto a s|_V$ is a bijection $\mathcal{O}_X(V) \to
L(V)$ for every open set $V \subseteq U$.  It is reducible because generators are written as pairs.
-/
abbrev GeneratorSections (X : RingedSpace.{u, u})
    (L : _root_.SheafOfModules.{u} (structureSheaf X.sheaf)) (U : Opens X.carrier) :=
  {s : L.val.obj (op U) // ∀ (V : Opens X.carrier) (h : V ≤ U),
    Function.Bijective (fun r : (structureSheaf X.sheaf).obj.obj (op V) ↦
      r • L.val.restrictₛₗ (homOfLE h).op s)}

variable (L : _root_.SheafOfModules.{u} (structureSheaf X.sheaf))

/-- The restriction of a generator on $U$ to $U$ is itself. -/
theorem generator_restrict_self (U : Opens X.carrier) (s : GeneratorSections X L U) :
    L.val.restrictₛₗ (homOfLE le_rfl).op s.val = s.val := by
  rw [PresheafOfModules.restrictₛₗ_apply,
    show homOfLE le_rfl = 𝟙 U from Subsingleton.elim _ _]
  simp

/-- If $t = as$ for two generators $s$ and $t$ on the same open set, then $a$ is a unit. -/
theorem isUnit_of_smul_eq_generator (U : Opens X.carrier) (s t : GeneratorSections X L U)
    (a : (structureSheaf X.sheaf).obj.obj (op U)) (ha : t.val = a • s.val) : IsUnit a := by
  have key (x y : GeneratorSections X L U) (c d : (structureSheaf X.sheaf).obj.obj (op U))
      (hc : x.val = c • y.val) (hd : y.val = d • x.val) : d * c = 1 := by
    refine (y.property U le_rfl).injective ?_
    rw [generator_restrict_self]
    calc (d * c) • y.val = d • x.val := by rw [mul_smul, ← hc]
      _ = (1 : (structureSheaf X.sheaf).obj.obj (op U)) • y.val := by rw [← hd, one_smul]
  obtain ⟨b, hb⟩ := (t.property U le_rfl).surjective s.val
  rw [generator_restrict_self] at hb
  exact ⟨⟨a, b, key s t b a hb.symm ha, key t s a b ha hb.symm⟩, rfl⟩

/-- The restriction of a generator to a smaller open set is a generator. -/
noncomputable def generatorRestrict {U V : Opens X.carrier} (h : V ≤ U)
    (s : GeneratorSections X L U) :
    GeneratorSections X L V := by
  refine ⟨L.val.restrictₛₗ (homOfLE h).op s.val, fun W k ↦ ?_⟩
  convert s.property W (k.trans h) using 1
  funext r
  congr 1
  change L.val.map (homOfLE k).op (L.val.map (homOfLE h).op s.val) =
    L.val.map (homOfLE (k.trans h)).op s.val
  rw [← PresheafOfModules.map_comp_apply]
  congr 2

/-- The section of the restricted generator is the restriction of the section. -/
@[simp]
theorem generatorRestrict_val {U V : Opens X.carrier} (h : V ≤ U)
    (s : GeneratorSections X L U) :
    (generatorRestrict L h s).val = L.val.restrictₛₗ (homOfLE h).op s.val :=
  rfl

/-- Restriction of generators is transitive. -/
theorem generatorRestrict_trans {U V W : Opens X.carrier} (h : V ≤ U) (k : W ≤ V)
    (s : GeneratorSections X L U) :
    generatorRestrict L k (generatorRestrict L h s) =
      generatorRestrict L (k.trans h) s := by
  refine Subtype.ext ?_
  change L.val.map (homOfLE k).op (L.val.map (homOfLE h).op s.val) =
    L.val.map (homOfLE (k.trans h)).op s.val
  rw [← PresheafOfModules.map_comp_apply]
  congr 2

/-- The image of a generator under an isomorphism of modules is a generator. -/
noncomputable def generatorMapIso {L M : _root_.SheafOfModules.{u} (structureSheaf X.sheaf)}
    (e : L ≅ M) (U : Opens X.carrier) (s : GeneratorSections X L U) :
    GeneratorSections X M U := by
  refine ⟨e.hom.val.app (op U) s.val, fun V h ↦ ?_⟩
  have hnat := PresheafOfModules.naturality_apply e.hom.val (homOfLE h).op s.val
  have he : Function.Bijective (e.hom.val.app (op V)) :=
    ConcreteCategory.bijective_of_isIso
      ((_root_.SheafOfModules.forget (structureSheaf X.sheaf) ⋙
        PresheafOfModules.evaluation _ (op V)).mapIso e).hom
  convert he.comp (s.property V h) using 1
  funext r
  change r • M.val.map (homOfLE h).op (e.hom.val.app (op U) s.val) =
    e.hom.val.app (op V) (r • L.val.map (homOfLE h).op s.val)
  rw [← hnat]
  exact ((e.hom.val.app (op V)).hom.map_smul r _).symm

/-- The section of the image of a generator under `e` is the image of the section. -/
@[simp]
theorem generatorMapIso_val {L M : _root_.SheafOfModules.{u} (structureSheaf X.sheaf)} (e : L ≅ M)
    (U : Opens X.carrier) (s : GeneratorSections X L U) :
    (generatorMapIso e U s).val = e.hom.val.app (op U) s.val :=
  rfl

/-- The section $1$ generates the structure sheaf on every open set. -/
noncomputable def unitGenerator (U : Opens X.carrier) :
    GeneratorSections X (_root_.SheafOfModules.unit (structureSheaf X.sheaf)) U :=
  ⟨(1 : (structureSheaf X.sheaf).obj.obj (op U)), fun V h ↦ by
    refine (congrArg Function.Bijective (funext fun r ↦ ?_)).mpr
      (Function.bijective_id (α := (structureSheaf X.sheaf).obj.obj (op V)))
    change r * (structureSheaf X.sheaf).obj.map (homOfLE h).op 1 = r
    rw [map_one, mul_one]⟩

/-- An isomorphism $L \cong \mathcal{O}_X$ gives a generator of $L$ on every open set $U$: the image
of the section $1$. -/
noncomputable def generatorOfIso {U : Opens X.carrier}
    (e : L ≅ _root_.SheafOfModules.unit (structureSheaf X.sheaf)) :
    GeneratorSections X L U :=
  generatorMapIso e.symm U (unitGenerator U)

/-- The scalar $a$ with $t = as$ for two generators $s$ and $t$ on the same open set. -/
noncomputable def generatorRatio (U : Opens X.carrier) (s t : GeneratorSections X L U) :
    (structureSheaf X.sheaf).obj.obj (op U) :=
  Classical.choose ((s.property U le_rfl).surjective t.val)

/-- The defining equation $t = as$ of the scalar $a$ of two generators $s$ and $t$. -/
theorem generatorRatio_spec (U : Opens X.carrier) (s t : GeneratorSections X L U) :
    t.val = generatorRatio L U s t • s.val := by
  have h : generatorRatio L U s t • L.val.restrictₛₗ (homOfLE le_rfl).op s.val = t.val :=
    Classical.choose_spec ((s.property U le_rfl).surjective t.val)
  rw [generator_restrict_self] at h
  exact h.symm

/-- The scalar of two generators is determined by its equation. -/
theorem generatorRatio_unique (U : Opens X.carrier) (s t : GeneratorSections X L U)
    (a : (structureSheaf X.sheaf).obj.obj (op U)) (ha : t.val = a • s.val) :
    a = generatorRatio L U s t := by
  refine (s.property U le_rfl).injective ?_
  rw [generator_restrict_self]
  exact ha.symm.trans (generatorRatio_spec L U s t)

/-- The scalar of two restricted generators is the restriction of their scalar. -/
theorem generatorRatio_restrict {U V : Opens X.carrier} (h : V ≤ U)
    (s t : GeneratorSections X L U) :
    generatorRatio L V (generatorRestrict L h s) (generatorRestrict L h t) =
      (structureSheaf X.sheaf).obj.map (homOfLE h).op (generatorRatio L U s t) := by
  refine (generatorRatio_unique L V _ _ _ ?_).symm
  change L.val.map (homOfLE h).op t.val =
    (structureSheaf X.sheaf).obj.map (homOfLE h).op (generatorRatio L U s t) •
      L.val.map (homOfLE h).op s.val
  rw [generatorRatio_spec L U s t]
  exact PresheafOfModules.map_smul L.val (homOfLE h).op _ _

/-- The scalars of three generators satisfy the cocycle identity. -/
theorem generatorRatio_comp (U : Opens X.carrier) (s t r : GeneratorSections X L U) :
    generatorRatio L U t r * generatorRatio L U s t = generatorRatio L U s r :=
  generatorRatio_unique L U s r _ <| by
    calc r.val = generatorRatio L U t r • t.val := generatorRatio_spec L U t r
      _ = generatorRatio L U t r • (generatorRatio L U s t • s.val) := by
          rw [generatorRatio_spec L U s t]
      _ = (generatorRatio L U t r * generatorRatio L U s t) • s.val := by rw [mul_smul]

/-- The scalar of a generator and itself is $1$. -/
@[simp]
theorem generatorRatio_self (U : Opens X.carrier) (s : GeneratorSections X L U) :
    generatorRatio L U s s = 1 :=
  (generatorRatio_unique L U s s 1 (one_smul _ _).symm).symm

/-- The scalar of two generators as a unit. -/
noncomputable def generatorRatioUnit (U : Opens X.carrier) (s t : GeneratorSections X L U) :
    ((structureSheaf X.sheaf).obj.obj (op U))ˣ :=
  (isUnit_of_smul_eq_generator L U s t _ (generatorRatio_spec L U s t)).unit

/-- The value of the unit of two generators is their scalar. -/
@[simp]
theorem generatorRatioUnit_val (U : Opens X.carrier) (s t : GeneratorSections X L U) :
    (generatorRatioUnit L U s t).val = generatorRatio L U s t := by
  simp [generatorRatioUnit]

/-- The unit of two generators is determined by its equation. -/
theorem generatorRatioUnit_eq (U : Opens X.carrier) (s t : GeneratorSections X L U)
    (a : ((structureSheaf X.sheaf).obj.obj (op U))ˣ) (ha : t.val = a.val • s.val) :
    generatorRatioUnit L U s t = a :=
  Units.ext <| by
    rw [generatorRatioUnit_val]
    exact (generatorRatio_unique L U s t a.val ha).symm

/-- The unit of two restricted generators is the restriction of their unit. -/
theorem generatorRatioUnit_restrict {U V : Opens X.carrier} (h : V ≤ U)
    (s t : GeneratorSections X L U) :
    generatorRatioUnit L V (generatorRestrict L h s) (generatorRestrict L h t) =
      Units.map ((structureSheaf X.sheaf).obj.map (homOfLE h).op).hom
        (generatorRatioUnit L U s t) :=
  Units.ext <| by
    change (generatorRatioUnit L V (generatorRestrict L h s) (generatorRestrict L h t)).val =
      ((structureSheaf X.sheaf).obj.map (homOfLE h).op).hom (generatorRatioUnit L U s t).val
    rw [generatorRatioUnit_val, generatorRatio_restrict, generatorRatioUnit_val]

/-- The units of three generators satisfy the cocycle identity. -/
theorem generatorRatioUnit_comp (U : Opens X.carrier) (s t r : GeneratorSections X L U) :
    generatorRatioUnit L U t r * generatorRatioUnit L U s t = generatorRatioUnit L U s r :=
  Units.ext <| by
    simp only [Units.val_mul, generatorRatioUnit_val]
    exact generatorRatio_comp L U s t r

/-- The unit of a generator and itself is $1$. -/
@[simp]
theorem generatorRatioUnit_self (U : Opens X.carrier) (s : GeneratorSections X L U) :
    generatorRatioUnit L U s s = 1 :=
  Units.ext <| by simp

/-- The unit of $t$ and $s$ is the inverse of the unit of $s$ and $t$. -/
theorem generatorRatioUnit_symm (U : Opens X.carrier) (s t : GeneratorSections X L U) :
    generatorRatioUnit L U t s = (generatorRatioUnit L U s t)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [generatorRatioUnit_comp, generatorRatioUnit_self]

end DCAG.SheafOfModules

end
