/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionDivision/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic

/-!
# Dividing a section of an invertible module by a nonvanishing section

Let `X` be a locally ringed space, `L` an invertible `𝒪_X`-module and `s` a global section of `L`.
Over an open `V` where `s` does not vanish, multiplication by `s` is a bijection `𝒪_X(V) → L(V)`;
the inverse sends `t` to the quotient `t / s`.

## Main definitions

* `divBySection`: the quotient `t / s` of a section `t` of `L` over an open `V` where the global
  section `s` does not vanish.

## Main results

* `smul_divBySection`: the defining property of the quotient: `(t / s) · s|_V = t`.
* `divBySection_eq_of_smul_eq`: the quotient `t / s` is the only function whose product with `s` is
  `t`.
* `divBySection_self`: `s / s = 1`.
* `divBySection_trans`: over an open where neither `s` nor `t` vanishes, `u / s = (u / t) · (t / s)`
  for every section `u`.
* `divBySection_mul_divBySection`: over an open where neither `s` nor `t` vanishes, `(t / s) · (s /
  t) = 1`.
* `isUnit_divBySection`: over an open where neither `s` nor `t` vanishes, `t / s` is a unit.
* `map_divBySection`: the quotient is compatible with restriction.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.SheafOfModules

variable {X : RingedSpace.{u, u}} [∀ x : X.carrier, IsLocalRing (ringStalk X x)]
  (L : SheafOfModules.{u} (structureSheafRing X))
  [IsInvertible X.presheaf (structureSheafRing X).property L]

/-- The quotient `t / s` of a section `t` of `L` over an open `V` where the global section `s` does
not vanish. -/
noncomputable def divBySection (s : L.sections) {V : Opens X.carrier}
    (hV : V ≤ nonvanishingOpen L s) (t : L.val.obj (op V)) : X.presheaf.obj (op V) :=
  (Equiv.ofBijective _ (bijective_smul_eval_of_le_nonvanishingOpen L s V hV)).symm t

/-- The defining property of the quotient: `(t / s) · s|_V = t`. -/
theorem smul_divBySection (s : L.sections) {V : Opens X.carrier}
    (hV : V ≤ nonvanishingOpen L s) (t : L.val.obj (op V)) :
    divBySection L s hV t • s.eval (op V) = t :=
  (Equiv.ofBijective _ (bijective_smul_eval_of_le_nonvanishingOpen L s V hV)).apply_symm_apply t

/-- The quotient `t / s` is the only function whose product with `s` is `t`. -/
theorem divBySection_eq_of_smul_eq (s : L.sections) {V : Opens X.carrier}
    (hV : V ≤ nonvanishingOpen L s) {t : L.val.obj (op V)} {c : X.presheaf.obj (op V)}
    (h : c • s.eval (op V) = t) : divBySection L s hV t = c :=
  (bijective_smul_eval_of_le_nonvanishingOpen L s V hV).1
    ((smul_divBySection L s hV t).trans h.symm)

/-- `s / s = 1`. -/
@[simp] theorem divBySection_self (s : L.sections) {V : Opens X.carrier}
    (hV : V ≤ nonvanishingOpen L s) : divBySection L s hV (s.eval (op V)) = 1 :=
  divBySection_eq_of_smul_eq L s hV (one_smul _ _)

/-- Over an open where neither `s` nor `t` vanishes, `u / s = (u / t) · (t / s)` for every section
`u`. -/
theorem divBySection_trans (s t : L.sections) {V : Opens X.carrier}
    (hVs : V ≤ nonvanishingOpen L s) (hVt : V ≤ nonvanishingOpen L t)
    (u : L.val.obj (op V)) :
    divBySection L s hVs u
      = divBySection L t hVt u * divBySection L s hVs (t.eval (op V)) :=
  divBySection_eq_of_smul_eq L s hVs (by
    rw [mul_smul, smul_divBySection, smul_divBySection])

/-- Over an open where neither `s` nor `t` vanishes, `(t / s) · (s / t) = 1`. -/
theorem divBySection_mul_divBySection (s t : L.sections) {V : Opens X.carrier}
    (hVs : V ≤ nonvanishingOpen L s) (hVt : V ≤ nonvanishingOpen L t) :
    divBySection L s hVs (t.eval (op V)) * divBySection L t hVt (s.eval (op V)) = 1 := by
  rw [mul_comm, ← divBySection_trans L s t hVs hVt, divBySection_self]

/-- Over an open where neither `s` nor `t` vanishes, `t / s` is a unit. -/
theorem isUnit_divBySection (s t : L.sections) {V : Opens X.carrier}
    (hVs : V ≤ nonvanishingOpen L s) (hVt : V ≤ nonvanishingOpen L t) :
    IsUnit (divBySection L s hVs (t.eval (op V))) :=
  have h := divBySection_mul_divBySection L s t hVs hVt
  ⟨⟨_, divBySection L t hVt (s.eval (op V)), h, (mul_comm _ _).trans h⟩, rfl⟩

omit [∀ x : X.carrier, IsLocalRing (ringStalk X x)]
  [IsInvertible X.presheaf (structureSheafRing X).property L] in
/-- The restriction to `W ≤ V` of the value of a global section over `V` is its value over `W`. -/
theorem secRestr_sections_eval (s : L.sections) {V W : Opens X.carrier} (h : W ≤ V) :
    ((L.val).restrictₛₗ ((homOfLE h).op)) (s.eval (op V)) = s.eval (op W) :=
  PresheafOfModules.sections_property s (homOfLE h).op

/-- The quotient is compatible with restriction. -/
theorem map_divBySection (s : L.sections) {V W : Opens X.carrier} (h : W ≤ V)
    (hV : V ≤ nonvanishingOpen L s) (t : L.val.obj (op V)) :
    (X.presheaf.map (homOfLE h).op).hom (divBySection L s hV t)
      = divBySection L s (h.trans hV) (((L.val).restrictₛₗ ((homOfLE h).op)) t) :=
  (divBySection_eq_of_smul_eq L s (h.trans hV) (by
    rw [← secRestr_sections_eval L s h]
    exact (map_smulₛₗ ((L.val).restrictₛₗ ((homOfLE h).op)) _ _).symm.trans
      (congrArg _ (smul_divBySection L s hV t)))).symm

end DCAG.SheafOfModules

end
