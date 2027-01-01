/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealBijection
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentAbelian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso

/-!
# Dévissage of coherent modules on a Noetherian algebraic space

A coherent module on a Noetherian algebraic space `X` has a finite filtration whose quotients are
direct images `i_*I` of sheaves of ideals on integral closed subspaces `i : Z ⟶ X`.  This file
states the filtration and the induction along it.

## Main definitions

* `closedSubfunctorSpace`, `closedSubfunctorι`: a closed subspace and its inclusion.
* `IsReducedIrreducible`: a subfunctor that is reduced with irreducible space of points.
* `HasIdealDevissage`: a module has such a filtration.
* `ClosedUnderCoherentExtensions`: a property is closed under extensions of coherent modules.
* `TwoOutOfThreeCoherent`: the two-out-of-three condition for coherent modules.

## Main results

* `isCoherent_of_iso`: coherence is invariant under isomorphism.
* `property_of_forall_hasIdealDevissage`: a property that is closed under extensions and holds for
  zero and for all `i_*I` holds for every coherent module, if these have the filtration.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 07UQ, 07UR, 07US, 08AN
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Coherence of a module on an algebraic space is invariant under isomorphism. -/
theorem isCoherent_of_iso {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) {M N : Modules.{u, m} B S hS F hF} (e : M ≅ N)
    (hM : IsCoherent B S hS F hF M) : IsCoherent B S hS F hF N :=
  { __ := SheafOfModules.IsQuasicoherentOnSite.of_iso e hM.toIsQuasicoherentOnSite
    __ := DCAG.SheafOfModules.isCoherentOnSite_of_iso e hM.toIsCoherentOnSite }

variable {X : AlgebraicSpaces B S hS}

/-- A closed subspace of an algebraic space, as an algebraic space over `S`. -/
abbrev closedSubfunctorSpace {Z : Subfunctor X.1} (hZ : IsClosedSubspace B S hS Z) :
    AlgebraicSpaces B S hS :=
  ⟨Z.toFunctor, hZ.1⟩

/-- The inclusion `i : Z ⟶ X` of a closed subspace. -/
abbrev closedSubfunctorι {Z : Subfunctor X.1} (hZ : IsClosedSubspace B S hS Z) :
    closedSubfunctorSpace B S hS hZ ⟶ X :=
  ObjectProperty.homMk Z.ι

/-- A subfunctor `Z` of an algebraic space is reduced and irreducible if it is étale locally reduced
and its space of points is irreducible. -/
abbrev IsReducedIrreducible (Z : Subfunctor X.1) : Prop :=
  HasEtaleLocalProperty B S hS Z.toFunctor (fun Y : Scheme.{u} ↦ IsReduced Y) ∧
    @IrreducibleSpace (points B S hS Z.toFunctor) (pointTopology B S hS Z.toFunctor)

/-- The conclusion of [Stacks, Tag 07UR] for a module `M` on `X`: there is a finite filtration `0 =
G 0 ⊆ … ⊆ G n = M` by coherent submodules such that each `G (j + 1) / G j` is `i_* I` for a reduced
irreducible closed subspace `i : Z ⟶ X` and a quasi-coherent sheaf of ideals `I ⊆ 𝒪_Z`. -/
def HasIdealDevissage (X : AlgebraicSpaces B S hS) (M : Modules.{u, u} B S hS X.1 X.2) : Prop :=
  ∃ (n : ℕ) (G : Fin (n + 1) → Subobject M) (hG : Monotone G),
    IsZero (G 0 : Modules.{u, u} B S hS X.1 X.2) ∧
    IsIso (G (Fin.last n)).arrow ∧
    (∀ j : Fin (n + 1), IsCoherent B S hS X.1 X.2 (G j : Modules.{u, u} B S hS X.1 X.2)) ∧
    ∀ j : Fin n, ∃ (Z : Subfunctor X.1) (hZ : IsClosedSubspace B S hS Z),
      IsReducedIrreducible B S hS Z ∧
      ∃ I : QuasicoherentIdeals B S hS (closedSubfunctorSpace B S hS hZ),
        ∃ (q : (G j.succ : Modules.{u, u} B S hS X.1 X.2) ⟶
            (modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj
              I.1.toSheafOfModules)
          (hq : Subobject.ofLE (G j.castSucc) (G j.succ) (hG j.castSucc_le_succ) ≫ q = 0),
          Nonempty (IsColimit (CokernelCofork.ofπ q hq))

/-- A property of `𝒪_X`-modules is closed under extensions of coherent modules: condition (1) of
[Stacks, Tag 07US]. -/
def ClosedUnderCoherentExtensions (X : AlgebraicSpaces B S hS)
    (P : Modules.{u, u} B S hS X.1 X.2 → Prop) : Prop :=
  ∀ E : ShortComplex (Modules.{u, u} B S hS X.1 X.2), E.ShortExact →
    IsCoherent B S hS X.1 X.2 E.X₁ → IsCoherent B S hS X.1 X.2 E.X₂ →
    IsCoherent B S hS X.1 X.2 E.X₃ → P E.X₁ → P E.X₃ → P E.X₂

/-- If two of the three terms of a short exact sequence of coherent modules have the property `P`,
then so has the third: condition (1) of [Stacks, Tag 08AN]. -/
def TwoOutOfThreeCoherent (X : AlgebraicSpaces B S hS)
    (P : Modules.{u, u} B S hS X.1 X.2 → Prop) : Prop :=
  ∀ E : ShortComplex (Modules.{u, u} B S hS X.1 X.2), E.ShortExact →
    IsCoherent B S hS X.1 X.2 E.X₁ → IsCoherent B S hS X.1 X.2 E.X₂ →
    IsCoherent B S hS X.1 X.2 E.X₃ →
    (P E.X₁ → P E.X₃ → P E.X₂) ∧ (P E.X₂ → P E.X₃ → P E.X₁) ∧ (P E.X₁ → P E.X₂ → P E.X₃)

/-- A property that holds for zero modules and is closed under extensions of coherent modules is
invariant under isomorphisms of coherent modules. -/
theorem property_of_iso (X : AlgebraicSpaces B S hS)
    (P : Modules.{u, u} B S hS X.1 X.2 → Prop)
    (hzero : ∀ M : Modules.{u, u} B S hS X.1 X.2, IsZero M → P M)
    (hext : ClosedUnderCoherentExtensions B S hS X P)
    {M N : Modules.{u, u} B S hS X.1 X.2} (hM : IsCoherent B S hS X.1 X.2 M)
    (hN : IsCoherent B S hS X.1 X.2 N) (e : M ≅ N) (h : P M) : P N := by
  obtain ⟨Zobj, hZobj⟩ := HasZeroObject.zero (C := Modules.{u, u} B S hS X.1 X.2)
  refine hext (ShortComplex.mk e.hom (0 : N ⟶ Zobj) (comp_zero)) ?_ hM hN
    (IsCoherent.of_isZero B S hS X.1 X.2 hZobj) h (hzero _ hZobj)
  refine ShortComplex.ShortExact.mk' ?_ inferInstance (hZobj.epi _)
  exact ShortComplex.exact_of_g_is_cokernel _
    (CokernelCofork.IsColimit.ofEpiOfIsZero _ (SplitEpi.epi ⟨e.inv, e.inv_hom_id⟩) hZobj)

/-- Suppose that every coherent module on `X` has a filtration as in `HasIdealDevissage`, and let
`P` be a property that holds for zero modules, is closed under extensions of coherent modules and
holds for the direct images of quasi-coherent sheaves of ideals on reduced irreducible closed
subspaces. Then `P` holds for every coherent module. -/
@[stacks 07US "from the filtration of Tag 07UR"]
theorem property_of_forall_hasIdealDevissage (X : AlgebraicSpaces B S hS)
    (hdev : ∀ M : Modules.{u, u} B S hS X.1 X.2, IsCoherent B S hS X.1 X.2 M →
      HasIdealDevissage B S hS X M)
    (P : Modules.{u, u} B S hS X.1 X.2 → Prop)
    (hzero : ∀ M : Modules.{u, u} B S hS X.1 X.2, IsZero M → P M)
    (hext : ClosedUnderCoherentExtensions B S hS X P)
    (hideal : ∀ (Z : Subfunctor X.1) (hZ : IsClosedSubspace B S hS Z),
      IsReducedIrreducible B S hS Z →
      ∀ I : QuasicoherentIdeals B S hS (closedSubfunctorSpace B S hS hZ),
        P ((modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj I.1.toSheafOfModules))
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : IsCoherent B S hS X.1 X.2 M) : P M := by
  obtain ⟨n, G, hG, hG0, hGn, hGcoh, hGstep⟩ := hdev M hM
  have hP : ∀ j : Fin (n + 1), P (G j : Modules.{u, u} B S hS X.1 X.2) := by
    refine Fin.induction (hzero _ hG0) ?_
    intro j ih
    obtain ⟨Z, hZ, hint, I, q, hq, ⟨hcol⟩⟩ := hGstep j
    have hQcoh : IsCoherent B S hS X.1 X.2
        ((modulePushforward B S hS (closedSubfunctorι B S hS hZ)).obj I.1.toSheafOfModules) :=
      isCoherent_of_iso B S hS X.2
        (IsColimit.coconePointUniqueUpToIso
          (cokernelIsCokernel
            (Subobject.ofLE (G j.castSucc) (G j.succ) (hG j.castSucc_le_succ))) hcol)
        (isCoherent_cokernel B S hS X.1 X.2 (hGcoh j.castSucc) (hGcoh j.succ) _)
    refine hext (ShortComplex.mk _ q hq) ?_ (hGcoh j.castSucc) (hGcoh j.succ) hQcoh ih
      (hideal Z hZ hint I)
    exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ hcol)
      inferInstance (epi_of_isColimit_cofork hcol)
  exact property_of_iso B S hS X P hzero hext (hGcoh (Fin.last n)) hM
    (asIso (G (Fin.last n)).arrow) (hP (Fin.last n))

end AlgebraicGeometry.Space

end
