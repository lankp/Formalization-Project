/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.InternalHom.Defs
public import FourierMukai.AlgebraicSpace.DqcFunctors.Defs
public import FourierMukai.AlgebraicSpace.Functors
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentWeakSerre
public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SmallEtaleDerivedPullbackSheafHomMap
public import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.QcqsDerivedCoherator
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedSheafHomQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SmallEtaleDerivedPullbackSheafHomMapPerfect

/-!
# The two internal Homs of GL26 §2.2, and Lemma 2.11 (`lem:internal_hom`)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.2,
subsection `sec:prelim_stacks_internal_homs`, over an algebraic space `X`:

* the derived sheaf Hom `R𝓗om(E, G) ∈ D(X)` (blackboard `ℝ𝓗om` in GL26), right adjoint of
  `- ⊗^L E` on `D(X)`.  This is AxiomMath's `smallEtaleDerivedSheafHom` with its adjunction
  `smallEtaleDerivedTensorSheafHomAdjunction` (Stacks 08J8), renamed, not redefined: `sheafHom`,
  `sheafHomObj`, `tensorSheafHomAdj`;
* the coherator `Q : D(X) ⥤ D_qc(X)`, a right adjoint of the inclusion `i : D_qc(X) ⥤ D(X)`.
  For `X` quasi-compact and quasi-separated it exists by Stacks 0CR4 (AxiomMath's
  `AlgebraicGeometry.Space.isLeftAdjoint_ι_qcohDerived`).  Everything below is stated for an
  arbitrary algebraic space `X` together with *any* adjunction `adj : i ⊣ Q`; `coheratorAdj`
  supplies one for qcqs `X` from `AlgebraicGeometry.Space.isLeftAdjoint_ι_qcohDerived`;
* the internal Hom of `D_qc(X)` (bold `𝐑𝓗om` in GL26): `qcHom adj E = Q ∘ R𝓗om(i E, i -)`,
  right adjoint of `- ⊗^L E` on `D_qc(X)` (`tensorQcRightQcHomAdj`).  `- ⊗^L E` preserves
  `D_qc(X)` by Stacks 08F5 (`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`).

## Main definitions

* `FourierMukai.AlgebraicSpace.coheratorAdj`: the adjunction `i ⊣ Q` of the coherator of a qcqs
  algebraic space (`coherator`).
* `FourierMukai.AlgebraicSpace.tensorQcRightQcHomAdj`: `(- ⊗^L E) ⊣ Q ∘ R𝓗om(i E, i -)` on
  `D_qc(X)`: the composite adjunction `(i ⊣ Q) ∘ (- ⊗^L i E ⊣ R𝓗om(i E, -))`, restricted along the
  fully faithful `i` ([GL26, Lemma 2.11]).
* `FourierMukai.AlgebraicSpace.tensorQcRightAdjointIsoQcHom`: Lemma 2.11 (`lem:internal_hom`): any
  right adjoint of `- ⊗^L E` on `D_qc(X)` is canonically isomorphic to `𝐑𝓗om(E, -) = Q ∘ R𝓗om(i E, i
  -)`.
* `FourierMukai.AlgebraicSpace.tensorQcRightAdjointObjIsoSheafHomObjOfDqc`: Lemma 2.11
  (`lem:internal_hom`): "in particular": if `R𝓗om(i E, i L)` has quasi-coherent cohomology, then
  `i 𝐑𝓗om(E, L) ≅ R𝓗om(i E, i L)`, the isomorphism of `tensorQcRightAdjointIsoQcHom` followed by
  the counit of `i ⊣ Q`.
* `FourierMukai.AlgebraicSpace.tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent`: Lemma
  2.11 (`lem:internal_hom`) with its last sentence: for `E` pseudo-coherent and `L ∈ D^+_qc(X)`,
  `i 𝐑𝓗om(E, L) ≅ R𝓗om(i E, i L)`.

## Main results

* `FourierMukai.AlgebraicSpace.isIso_counit_app_of_mem`: the counit `i Q M ⟶ M` of any adjunction
  `i ⊣ Q` is invertible at an object `M` of `D(X)` with quasi-coherent cohomology.
* `FourierMukai.AlgebraicSpace.sheafHomObj_mem_Dqc_of_isPseudoCoherent`: Lemma 2.11
  (`lem:internal_hom`): last sentence (Stacks 0A8A,
  `AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom`): for `E` pseudo-coherent and `L
  ∈ D^+_qc(X)`, `R𝓗om(E, L)` has quasi-coherent cohomology.
* `FourierMukai.AlgebraicSpace.sheafHomObj_mem_Dqc_of_perfect`: the perfect case of Stacks 0A8A
  (`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom`): for `E` perfect and `L ∈
  D_qc(X)`, `R𝓗om(E, L)` has quasi-coherent cohomology.

## Implementation notes

### Lemma 2.11 (`lem:internal_hom`)

GL26 defines `𝐑𝓗om(E, -)` as *the* right adjoint of `- ⊗^L E` on `D_qc(X)` and proves
`𝐑𝓗om(E, L) ≅ Q(R𝓗om(i E, i L))` by uniqueness of adjoints.  Here: `tensorQcRightAdjointIsoQcHom`
gives, for every right adjoint `R` of `- ⊗^L E` on `D_qc(X)`, the canonical natural isomorphism
`R ≅ Q ∘ R𝓗om(i E, i -)`; `tensorQcRightAdjointObjIsoSheafHomObjOfDqc` gives
`i(R L) ≅ R𝓗om(i E, i L)` when `R𝓗om(i E, i L)` has quasi-coherent cohomology (the counit of `i ⊣ Q`
is invertible there); `sheafHomObj_mem_Dqc_of_isPseudoCoherent` is the last sentence of the lemma
(Stacks 0A8A, `AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom`), and
`sheafHomObj_mem_Dqc_of_perfect` its perfect variant.

### Formal statements

The coherator `Q` (a right adjoint of the inclusion `i : D_qc(X) ⟶ D(𝒪_X)`) is data, so the
statements cover every `X` for which it exists, in particular every qcqs `X` (`coheratorAdj`).
This is GL26's hypothesis: Lemma 2.11 is stated for an algebraic space `X` such that `i` admits a
right adjoint `Q`.

## References

* [GL26] Lemma 2.11.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08F5, 08J8, 0A8A, 0CR4.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The coherator -/

/-- **The coherator of a qcqs algebraic space** (GL26 `sec:prelim_stacks_internal_homs`, Stacks
0CR4): for `X` quasi-compact and quasi-separated, a right adjoint `Q` of the inclusion
`i : D_qc(X) ⥤ D(X)`, from `AlgebraicGeometry.Space.isLeftAdjoint_ι_qcohDerived`. -/
def coherator
    (X : AlgebraicSpaces B S hS) (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsQuasiSeparatedSpace X) : D B S hS X ⥤ (Dqc X).FullSubcategory :=
  haveI : (Dqc X).ι.IsLeftAdjoint := AlgebraicGeometry.Space.isLeftAdjoint_ι_qcohDerived
    B.contains_terminal X hqc
    hqs
  (Dqc X).ι.rightAdjoint

/-- The adjunction `i ⊣ Q` of the coherator of a qcqs algebraic space (`coherator`). -/
def coheratorAdj
    (X : AlgebraicSpaces B S hS) (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsQuasiSeparatedSpace X) :
    (Dqc X).ι ⊣ coherator X hqc hqs :=
  haveI : (Dqc X).ι.IsLeftAdjoint := AlgebraicGeometry.Space.isLeftAdjoint_ι_qcohDerived
    B.contains_terminal X hqc
    hqs
  Adjunction.ofIsLeftAdjoint (Dqc X).ι

/-- The counit `i Q M ⟶ M` of any adjunction `i ⊣ Q` is invertible at an object `M` of `D(X)`
with quasi-coherent cohomology. -/
theorem isIso_counit_app_of_mem {X : AlgebraicSpaces B S hS}
    {Q : D B S hS X ⥤ (Dqc X).FullSubcategory} (adj : (Dqc X).ι ⊣ Q) {M : D B S hS X}
    (hM : Dqc X M) : IsIso (adj.counit.app M) :=
  adj.isIso_counit_app_of_iso (Y := ⟨M, hM⟩) (Iso.refl _)

/-! ### The internal Hom of `D_qc(X)` -/

/-- `𝐑𝓗om(E, A) ≅ R𝓗om(E, A)` in `D(X)` when `R𝓗om(E, A)` has quasi-coherent cohomology
(GL26 Lemma 2.11): the counit of `i ⊣ Q` at `R𝓗om(E, A)`. -/
def qcHomObjIso {X : AlgebraicSpaces B S hS} {Q : D B S hS X ⥤ (Dqc X).FullSubcategory}
    (adj : (Dqc X).ι ⊣ Q) (E A : (Dqc X).FullSubcategory) (h : Dqc X (sheafHomObj E.obj A.obj)) :
    ((qcHom adj E).obj A).obj ≅ sheafHomObj E.obj A.obj :=
  @asIso _ _ _ _ (adj.counit.app (sheafHomObj E.obj A.obj)) (isIso_counit_app_of_mem adj h)

/-- **`(- ⊗^L E) ⊣ Q ∘ R𝓗om(i E, i -)` on `D_qc(X)`**: the composite adjunction
`(i ⊣ Q) ∘ (- ⊗^L i E ⊣ R𝓗om(i E, -))`, restricted along the fully faithful `i`
([GL26, Lemma 2.11]). -/
def tensorQcRightQcHomAdj {X : AlgebraicSpaces B S hS}
    {Q : D B S hS X ⥤ (Dqc X).FullSubcategory} (adj : (Dqc X).ι ⊣ Q)
    (E : (Dqc X).FullSubcategory) : tensorQcRight E ⊣ qcHom adj E :=
  Adjunction.restrictFullyFaithful (iC := 𝟭 _) (iD := (Dqc X).ι)
    (adj.comp (tensorSheafHomAdj E.obj)) (Functor.FullyFaithful.id _)
    (ObjectProperty.fullyFaithfulι _)
    (Functor.leftUnitor _ ≪≫ ((Dqc X).liftCompιIso _ _).symm) (Functor.rightUnitor _).symm

/-- The adjunction on `D_qc` is the restriction of the one on `D(𝒪_X)`. -/
theorem tensorQcRightQcHomAdj_eq {X : AlgebraicSpaces B S hS}
    {Q : D B S hS X ⥤ (Dqc X).FullSubcategory} (adj : (Dqc X).ι ⊣ Q)
    (E : (Dqc X).FullSubcategory) : tensorQcRightQcHomAdj adj E =
      Adjunction.restrictFullyFaithful (iC := 𝟭 _) (iD := (Dqc X).ι)
        (adj.comp (tensorSheafHomAdj E.obj)) (Functor.FullyFaithful.id _)
        (ObjectProperty.fullyFaithfulι _)
        (Functor.leftUnitor _ ≪≫ ((Dqc X).liftCompιIso _ _).symm) (Functor.rightUnitor _).symm :=
  rfl

/-- **Lemma 2.11** (`lem:internal_hom`), main statement.  Let `X` be an algebraic space with a
coherator `adj : i ⊣ Q` and `E ∈ D_qc(X)`.  For any right adjoint `R` of `- ⊗^L E` on `D_qc(X)`
(GL26's `𝐑𝓗om(E, -)`, defined as such a right adjoint), the canonical isomorphism
`𝐑𝓗om(E, -) ≅ Q(R𝓗om(i E, i -))` (uniqueness of adjoints). -/
@[paper GL26 "lem:internal_hom" "for every coherator Q"]
def tensorQcRightAdjointIsoQcHom {X : AlgebraicSpaces B S hS}
    {Q : D B S hS X ⥤ (Dqc X).FullSubcategory} (adj : (Dqc X).ι ⊣ Q)
    (E : (Dqc X).FullSubcategory) {R : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory}
    (adjR : tensorQcRight E ⊣ R) : R ≅ qcHom adj E :=
  adjR.rightAdjointUniq (tensorQcRightQcHomAdj adj E)

/-- **Lemma 2.11** (`lem:internal_hom`), "in particular": if `R𝓗om(i E, i L)` has quasi-coherent
cohomology, then `i 𝐑𝓗om(E, L) ≅ R𝓗om(i E, i L)`, the isomorphism of `tensorQcRightAdjointIsoQcHom`
followed by the counit of `i ⊣ Q`. -/
def tensorQcRightAdjointObjIsoSheafHomObjOfDqc {X : AlgebraicSpaces B S
    hS}
    {Q : D B S hS X ⥤ (Dqc X).FullSubcategory} (adj : (Dqc X).ι ⊣ Q)
    (E : (Dqc X).FullSubcategory) {R : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory}
    (adjR : tensorQcRight E ⊣ R) (L : (Dqc X).FullSubcategory)
    (hEL : Dqc X (sheafHomObj E.obj L.obj)) :
    (Dqc X).ι.obj (R.obj L) ≅ sheafHomObj E.obj L.obj :=
  (Dqc X).ι.mapIso ((tensorQcRightAdjointIsoQcHom adj E adjR).app L) ≪≫
    @asIso _ _ _ _ (adj.counit.app (sheafHomObj E.obj L.obj)) (isIso_counit_app_of_mem adj hEL)

/-- The isomorphism of `tensorQcRightAdjointObjIsoSheafHomObjOfDqc` is the image of the isomorphism
of `tensorQcRightAdjointIsoQcHom` followed by the counit. -/
theorem tensorQcRightAdjointObjIsoSheafHomObjOfDqc_hom {X :
    AlgebraicSpaces B S hS}
    {Q : D B S hS X ⥤ (Dqc X).FullSubcategory} (adj : (Dqc X).ι ⊣ Q)
    (E : (Dqc X).FullSubcategory) {R : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory}
    (adjR : tensorQcRight E ⊣ R) (L : (Dqc X).FullSubcategory)
    (hEL : Dqc X (sheafHomObj E.obj L.obj)) :
    (tensorQcRightAdjointObjIsoSheafHomObjOfDqc adj E adjR L hEL).hom =
      (Dqc X).ι.map ((tensorQcRightAdjointIsoQcHom adj E adjR).hom.app L) ≫
        adj.counit.app (sheafHomObj E.obj L.obj) :=
  rfl

/-- **Lemma 2.11** (`lem:internal_hom`), last sentence (Stacks 0A8A,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom`): for `E`
pseudo-coherent and `L ∈ D^+_qc(X)`, `R𝓗om(E, L)` has quasi-coherent cohomology. -/
theorem sheafHomObj_mem_Dqc_of_isPseudoCoherent
    {X : AlgebraicSpaces B S hS} {E L : D B S hS X} (hE : IsPseudoCoherent X E)
    (hL : DplusQc X L) : Dqc X (sheafHomObj E L) :=
  AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom X E L (Or.inl ⟨hE, hL⟩)

/-- The perfect case of Stacks 0A8A
(`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom`): for `E` perfect and `L ∈
D_qc(X)`,
`R𝓗om(E, L)` has quasi-coherent cohomology. -/
theorem sheafHomObj_mem_Dqc_of_perfect {X : AlgebraicSpaces B S hS}
    {E L : D B S hS X} (hE : Perf X E) (hL : Dqc X L) : Dqc X (sheafHomObj E L) :=
  AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom X E L (Or.inr ⟨hE, hL⟩)

/-- **Lemma 2.11** (`lem:internal_hom`) with its last sentence: for `E` pseudo-coherent and
`L ∈ D^+_qc(X)`, `i 𝐑𝓗om(E, L) ≅ R𝓗om(i E, i L)`. -/
@[paper GL26 "lem:internal_hom" "last sentence, for every coherator Q"]
def tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent
    {X : AlgebraicSpaces B S hS} {Q : D B S hS X ⥤ (Dqc X).FullSubcategory}
    (adj : (Dqc X).ι ⊣ Q) (E : (Dqc X).FullSubcategory)
    {R : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adjR : tensorQcRight E ⊣ R)
    (hE : IsPseudoCoherent X E.obj) (L : (Dqc X).FullSubcategory) (hL : DplusQc X L.obj) :
    (Dqc X).ι.obj (R.obj L) ≅ sheafHomObj E.obj L.obj :=
  tensorQcRightAdjointObjIsoSheafHomObjOfDqc adj E adjR L (sheafHomObj_mem_Dqc_of_isPseudoCoherent
      hE hL)

end FourierMukai.AlgebraicSpace
