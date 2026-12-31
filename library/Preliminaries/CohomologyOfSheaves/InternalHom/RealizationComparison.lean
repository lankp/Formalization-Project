/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/RealizationComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.Defs
public import Preliminaries.DerivedCategories.ComponentIso

/-!
# The uniqueness of the internal Hom complex

Let `K` and `I` be complexes of modules on a ringed space. An internal Hom complex of `K` and `I` is
determined by its sections, the Hom complexes of the restrictions. So any two are canonically
isomorphic.

## Main definitions

* `DCAG.SheafOfModules.SheafHomComplex.isoOfRealizations`: the canonical isomorphism.

## Main results

* `DCAG.SheafOfModules.SheafHomComplex.isoOfRealizations_sectionsIso`: it is compatible with the
  descriptions of the sections.

## References

* [Stacks Project, Tag 0A8S](https://stacks.math.columbia.edu/tag/0A8S)
* [Stacks Project, Tag 0A8L](https://stacks.math.columbia.edu/tag/0A8L)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite DCAG.Homology

universe u

namespace DCAG.SheafOfModules

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  {K I : CochainComplex (StructureSheafModules Rc) ℤ}

/-- The cochain of a local section of an internal Hom complex. It is reducible since it only
abbreviates a value of the identification of the sections. -/
abbrev localCochain (H : SheafHomComplex Rc K I) (U : Opens X) (n : ℤ)
    (s : (H.obj.X n).val.obj (op U)) :
    CochainComplex.HomComplex.Cochain (restrictComplex Rc K U) (restrictComplex Rc I U) n :=
  AddCommGrpCat.Hom.hom ((H.sectionsIso U).hom.f n) s

/-- The section identification of a realization turns the differential of the underlying
complex into the differential `δ` of the Hom complex. -/
lemma localCochain_d (H : SheafHomComplex Rc K I) (U : Opens X) (n m : ℤ)
    (s : (H.obj.X n).val.obj (op U)) :
    localCochain Rc H U m ((H.obj.d n m).val.app (op U) s) =
      CochainComplex.HomComplex.δ n m (localCochain Rc H U n s) :=
  (congrArg (fun f ↦ f s) ((H.sectionsIso U).hom.comm n m)).symm

/-- Two morphisms into a degree of the complex underlying a realization agree as soon as the
local Hom cochains of their values agree. -/
lemma hom_ext (H : SheafHomComplex Rc K I) {P : StructureSheafModules Rc} {n : ℤ}
    {f g : P ⟶ H.obj.X n}
    (h : ∀ (U : Opens X) (s : P.val.obj (op U)),
      localCochain Rc H U n (f.val.app (op U) s) = localCochain Rc H U n (g.val.app (op U) s)) :
    f = g := by
  ext U s
  exact componentIso_hom_injective (H.sectionsIso U.unop) n (h U.unop s)

/-- The value of a local section `s` of degree `n` of an internal Hom complex at a section of `K` of
degree `p` over an open `V ≤ U`. It is reducible since it only abbreviates this value. -/
abbrev applyOver (H : SheafHomComplex Rc K I) (U : Opens X) (n p q : ℤ)
    (hpq : p + n = q) (s : (H.obj.X n).val.obj (op U)) {V : Opens X} (hVU : V ≤ U)
    (x : (K.X p).val.obj (op V)) : (I.X q).val.obj (op V) :=
  ((localCochain Rc H U n s).v p q hpq).val.app (op (Over.mk (homOfLE hVU))) x

/-- `DCAG.SheafOfModules.SheafHomComplex.restrict_natural`, read through `applyOver`. -/
private lemma applyOver_restrict (H : SheafHomComplex Rc K I) {U V : Opens X} (hVU : V ≤ U)
    (n p q : ℤ) (hpq : p + n = q) (s : (H.obj.X n).val.obj (op U)) {W : Opens X} (hWV : W ≤ V)
    (x : (K.X p).val.obj (op W)) :
    applyOver Rc H U n p q hpq s (le_trans hWV hVU) x =
      applyOver Rc H V n p q hpq ((H.obj.X n).val.map (homOfLE hVU).op s) hWV x :=
  H.restrict_natural hVU n p q hpq s hWV x

/-- `DCAG.SheafOfModules.SheafHomComplex.smul_natural`, read through `applyOver`. -/
private lemma applyOver_smul (H : SheafHomComplex Rc K I) (U : Opens X)
    (r : (structureSheaf Rc).obj.obj (op U)) (n p q : ℤ) (hpq : p + n = q)
    (s : (H.obj.X n).val.obj (op U)) {V : Opens X} (hVU : V ≤ U)
    (x : (K.X p).val.obj (op V)) :
    applyOver Rc H U n p q hpq (r • s) hVU x =
      ((structureSheaf Rc).obj.map (homOfLE hVU).op r) • applyOver Rc H U n p q hpq s hVU x :=
  H.smul_natural U r n p q hpq s hVU x

/-- Two local sections of a realization are equal as soon as they have the same value on every
section of `K` over an open below `U`. -/
private lemma ext_of_applyOver (H : SheafHomComplex Rc K I) {U : Opens X} {n : ℤ}
    {s t : (H.obj.X n).val.obj (op U)}
    (h : ∀ (p q : ℤ) (hpq : p + n = q) {V : Opens X} (hVU : V ≤ U) (x : (K.X p).val.obj (op V)),
      applyOver Rc H U n p q hpq s hVU x = applyOver Rc H U n p q hpq t hVU x) : s = t := by
  apply componentIso_hom_injective (H.sectionsIso U) n
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  ext W x
  exact h p q hpq W.unop.hom.le x

section Compare

variable (H H' H'' : SheafHomComplex Rc K I)

/-- The map on sections over `U` in degree `n` underlying the comparison of two realizations:
read the section through the identification of the first realization, then read the resulting
Hom cochain back through the identification of the second. -/
def compareFun (n : ℤ) (U : Opens X) (s : (H.obj.X n).val.obj (op U)) :
    (H'.obj.X n).val.obj (op U) :=
  ((H'.sectionsIso U).inv.f n).hom (localCochain Rc H U n s)

/-- The defining property of `compareFun`: it does not change the local Hom cochain. -/
lemma localCochain_compareFun (n : ℤ) (U : Opens X)
    (s : (H.obj.X n).val.obj (op U)) :
    localCochain Rc H' U n (compareFun Rc H H' n U s) = localCochain Rc H U n s :=
  componentIso_inv_hom_apply (H'.sectionsIso U) n _

/-- `compareFun` does not change the value of a local section on a section of `K`. -/
private lemma applyOver_compareFun (U : Opens X) (n p q : ℤ) (hpq : p + n = q)
    (s : (H.obj.X n).val.obj (op U)) {V : Opens X} (hVU : V ≤ U)
    (x : (K.X p).val.obj (op V)) :
    applyOver Rc H' U n p q hpq (compareFun Rc H H' n U s) hVU x =
      applyOver Rc H U n p q hpq s hVU x :=
  congrArg (fun z : CochainComplex.HomComplex.Cochain
      (restrictComplex Rc K U) (restrictComplex Rc I U) n ↦
        ((z.v p q hpq).val.app (op (Over.mk (homOfLE hVU))) x : (I.X q).val.obj (op V)))
    (localCochain_compareFun Rc H H' n U s)

/-- The comparison map on sections is additive. -/
lemma compareFun_add (n : ℤ) (U : Opens X)
    (s t : (H.obj.X n).val.obj (op U)) :
    compareFun Rc H H' n U (s + t) =
      compareFun Rc H H' n U s + compareFun Rc H H' n U t :=
  map_add (((H'.sectionsIso U).inv.f n).hom.comp ((H.sectionsIso U).hom.f n).hom) s t

/-- The comparison map on sections is linear over the sections of the structure sheaf. -/
lemma compareFun_smul (n : ℤ) (U : Opens X)
    (r : (structureSheaf Rc).obj.obj (op U)) (s : (H.obj.X n).val.obj (op U)) :
    compareFun Rc H H' n U (r • s) = r • compareFun Rc H H' n U s := by
  refine ext_of_applyOver Rc H' fun p q hpq V hVU x ↦ ?_
  rw [applyOver_compareFun, applyOver_smul, applyOver_smul, applyOver_compareFun]

/-- The comparison maps on sections are compatible with restriction to a smaller open. -/
lemma compareFun_restrict (n : ℤ) {U V : Opens X} (hVU : V ≤ U)
    (s : (H.obj.X n).val.obj (op U)) :
    compareFun Rc H H' n V ((H.obj.X n).val.map (homOfLE hVU).op s) =
      (H'.obj.X n).val.map (homOfLE hVU).op (compareFun Rc H H' n U s) := by
  refine ext_of_applyOver Rc H' fun p q hpq W hWV x ↦ ?_
  exact (applyOver_compareFun Rc H H' V n p q hpq _ hWV x).trans
    ((applyOver_restrict Rc H hVU n p q hpq s hWV x).symm.trans
      ((applyOver_compareFun Rc H H' U n p q hpq s _ x).symm.trans
        (applyOver_restrict Rc H' hVU n p q hpq _ hWV x)))

/-- The comparison of two realizations in a single degree, as a morphism of sheaves of
modules. -/
def compareHom (n : ℤ) : H.obj.X n ⟶ H'.obj.X n :=
  ⟨{ app := fun U ↦ ModuleCat.ofHom
       { toFun := fun s ↦ compareFun Rc H H' n U.unop s
         map_add' := fun s t ↦ compareFun_add Rc H H' n U.unop s t
         map_smul' := fun r s ↦ compareFun_smul Rc H H' n U.unop r s }
     naturality := fun {_ _} i ↦ ModuleCat.hom_ext <| LinearMap.ext fun s ↦
       compareFun_restrict Rc H H' n i.unop.le s }⟩

/-- The comparison of a realization with itself is the identity. -/
lemma compareHom_self (n : ℤ) : compareHom Rc H H n = 𝟙 (H.obj.X n) :=
  hom_ext Rc H (fun U s ↦ localCochain_compareFun Rc H H n U s)

/-- The comparison morphisms compose. -/
lemma compareHom_comp (n : ℤ) :
    compareHom Rc H H' n ≫ compareHom Rc H' H'' n = compareHom Rc H H'' n :=
  hom_ext Rc H'' (fun U s ↦
    (localCochain_compareFun Rc H' H'' n U (compareFun Rc H H' n U s)).trans
      ((localCochain_compareFun Rc H H' n U s).trans
        (localCochain_compareFun Rc H H'' n U s).symm))

/-- The comparison of two realizations, as a morphism of complexes. -/
def compareComplexHom : H.obj ⟶ H'.obj where
  f n := compareHom Rc H H' n
  comm' n m _ := hom_ext Rc H' (fun U s ↦ by
    calc localCochain Rc H' U m
            ((compareHom Rc H H' n ≫ H'.obj.d n m).val.app (op U) s)
        = CochainComplex.HomComplex.δ n m
            (localCochain Rc H' U n (compareFun Rc H H' n U s)) :=
          localCochain_d Rc H' U n m (compareFun Rc H H' n U s)
      _ = CochainComplex.HomComplex.δ n m (localCochain Rc H U n s) :=
          congrArg _ (localCochain_compareFun Rc H H' n U s)
      _ = localCochain Rc H U m ((H.obj.d n m).val.app (op U) s) :=
          (localCochain_d Rc H U n m s).symm
      _ = localCochain Rc H' U m
            ((H.obj.d n m ≫ compareHom Rc H H' m).val.app (op U) s) :=
          (localCochain_compareFun Rc H H' m U ((H.obj.d n m).val.app (op U) s)).symm)

end Compare

/-- The canonical isomorphism of two internal Hom complexes of `K` and `I`. -/
def isoOfRealizations (H H' : SheafHomComplex Rc K I) : H.obj ≅ H'.obj where
  hom := compareComplexHom Rc H H'
  inv := compareComplexHom Rc H' H
  hom_inv_id := HomologicalComplex.Hom.ext <| funext fun n ↦
    (compareHom_comp Rc H H' H n).trans (compareHom_self Rc H n)
  inv_hom_id := HomologicalComplex.Hom.ext <| funext fun n ↦
    (compareHom_comp Rc H' H H' n).trans (compareHom_self Rc H' n)

/-- The canonical isomorphism of two internal Hom complexes is compatible with the descriptions of
their sections. -/
theorem isoOfRealizations_sectionsIso (H H' : SheafHomComplex Rc K I) (U : Opens X) (n : ℤ)
    (s : (H.obj.X n).val.obj (op U)) :
    (AddCommGrpCat.Hom.hom ((H'.sectionsIso U).hom.f n))
        (((isoOfRealizations Rc H H').hom.f n).val.app (op U) s) =
      (AddCommGrpCat.Hom.hom ((H.sectionsIso U).hom.f n)) s :=
  localCochain_compareFun Rc H H' n U s

end DCAG.SheafOfModules

end
