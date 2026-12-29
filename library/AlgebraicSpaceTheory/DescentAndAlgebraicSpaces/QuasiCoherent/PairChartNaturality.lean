/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/PairChartNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FullyFaithful

/-!
# The pairwise condition of a descent datum as naturality across the members of a family

Let `X` be an algebraic space over a scheme `S` and let `(f i : Y i ⟶ X)` be a family of
algebraic spaces étale over `X`.  A morphism of the canonical descent data of Stacks 04W5 of two
`𝒪_X`-modules `M`, `N` is a family of morphisms `w i : (f i)^*M ⟶ (f i)^*N` subject to the
pairwise condition on the fibre products `Y i ×_X Y j`.  Along an étale morphism the inverse
image is restriction of sections, by Stacks 03LW, so each `w i` becomes a morphism
`AlgebraicGeometry.Space.QuasiCoherentDescent.etaleForm` of the étale restrictions, acting on
sections of `M` over the charts of `X` of the form `V ≫ f i`.

The result of this file is that the pairwise condition says exactly that this action is natural
in *arbitrary* morphisms of such charts, including morphisms that pass from a chart of one member
of the family to a chart of another:
`AlgebraicGeometry.Space.QuasiCoherentDescent.etaleForm_naturality`.  That is the form in which a
morphism of descent data becomes a morphism of the two modules read on the charts of `X` that
come from the family.

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleSect₂Inv` inverts the reading of a section
  of an iterated inverse image over a twice composed chart.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.PairChartData` bundles the geometry of a chart of
  `Y i ×_X Y j` that factors a given morphism of charts of `X`: the chart itself, its comparisons
  with the two given charts, the invertibility of the first of them, the identification of the
  two charts of `X` it induces, and the factorization.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleForm_val_app_restrict`: the étale form of a
  morphism of inverse images commutes, on sections, with restriction along a morphism of charts
  of the source.

## Implementation notes

Three shapes of the elaborator are worked around, and the arrangement of the file is what avoids
them.

The chart of `Y i ×_X Y j` attached to a morphism of charts of `X`, namely
`AlgebraicGeometry.Space.QuasiCoherentDescent.pairChart`, carries the universal morphism into a
fibre product of presheaves together with two proofs of étaleness obtained by cancellation;
naming it in a statement makes the elaborator rebuild all of that, and that does not terminate.
This is why `AlgebraicGeometry.Space.QuasiCoherentDescent.PairChartData` exists: every statement
below mentions only a variable of that structure and its fields, the chart appears only inside
the proof of `AlgebraicGeometry.Space.QuasiCoherentDescent.nonempty_pairChartData`, and a
consumer obtains an inhabitant of the structure rather than the chart.  For the same reason the
pairwise condition is first read at an *arbitrary* chart of the fibre product, where nothing has
to be rebuilt, and only afterwards instantiated.

The proof that transfers the pairwise condition along the factoring chart is written as a chain
of equalities between terms whose types are stated explicitly, rather than as a sequence of
rewrites of the goal.  A rewrite of this goal produces a term which is type-correct only at the
default transparency — the small étale site of an algebraic space and the underlying category of
its ringed site are two descriptions of one category — and the next `isDefEq` against such a term
does not terminate.

The identification of the two charts of `X` that a chart of the fibre product induces is carried
by the structure as a *morphism* together with the two ways it inverts the transport of sections,
rather than as an equality of charts.  The reason is that this equality holds in two
definitionally equal shapes, at the composite morphisms `pairFst ≫ f i` and `pairSnd ≫ f j` and
at the iterated postcompositions, and the two consumers of it need different ones; a rewrite
cannot see through the difference, whereas the structure's morphism is a variable and matches
either.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 04W3](https://stacks.math.columbia.edu/tag/04W3)
* [Stacks Project, Tag 04W5](https://stacks.math.columbia.edu/tag/04W5)
* [Stacks Project, Tag 04W6](https://stacks.math.columbia.edu/tag/04W6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {C D : AlgebraicSpaces B S hS}

/-! ### Restriction along an invertible morphism of charts -/

/-- Restricting a section along an invertible morphism of charts and back leaves it
unchanged. -/
theorem val_map_inv_val_map (A : AlgebraicSpaces B S hS) (M : Modules.{u, u} B S hS A.1 A.2)
    {U₁ U₂ : SmallEtale B S hS A.1} (c : U₁ ⟶ U₂) [IsIso c] (t : M.val.obj (.op U₂)) :
    M.val.map (inv c).op (M.val.map c.op t) = t := by
  rw [val_map_comp, IsIso.inv_hom_id]
  simp only [op_id]
  exact CategoryTheory.congr_fun (M.val.map_id (.op U₂)) t

/-- Restriction of sections along an invertible morphism of charts is injective. -/
theorem val_map_injective_of_isIso (A : AlgebraicSpaces B S hS)
    (M : Modules.{u, u} B S hS A.1 A.2) {U₁ U₂ : SmallEtale B S hS A.1} (c : U₁ ⟶ U₂)
    [IsIso c] {t t' : M.val.obj (.op U₂)}
    (h : M.val.map c.op t = M.val.map c.op t') : t = t' :=
  ((val_map_inv_val_map B S hS A M c t).symm.trans
      (congrArg (fun z => M.val.map (inv c).op z) h)).trans
    (val_map_inv_val_map B S hS A M c t')

/-- Restriction of a section along two equal morphisms of charts agrees. -/
theorem val_map_congr_of_eq (A : AlgebraicSpaces B S hS) (M : Modules.{u, u} B S hS A.1 A.2)
    {U₁ U₂ : SmallEtale B S hS A.1} {c c' : U₁ ⟶ U₂} (h : c = c')
    (t : M.val.obj (.op U₂)) :
    M.val.map c.op t = M.val.map c'.op t := by
  rw [h]

/-! ### Restriction of sections of an étale restriction -/

/-- Restricting a section of the étale restriction of a module along a morphism of charts of the
source is restricting it along the induced morphism of charts of the target. -/
theorem etaleModulePullback_val_map_apply (g : D ⟶ C) (hg : IsEtale B S hS g.hom)
    (M : Modules.{u, u} B S hS C.1 C.2) {U U' : SmallEtale B S hS D.1} (c : U' ⟶ U)
    (t : M.val.obj (.op ((smallEtalePostcomp B S hS g hg).obj U))) :
    ((etaleModulePullback.{u, u} B S hS g hg).obj M).val.map c.op t =
      M.val.map ((smallEtalePostcomp B S hS g hg).map c).op t :=
  rfl

/-- The étale form of a morphism of inverse images commutes, on sections, with restriction along
a morphism of charts of the source. -/
theorem etaleForm_val_app_restrict (g : D ⟶ C) (hg : IsEtale B S hS g.hom)
    {M N : Modules.{u, u} B S hS C.1 C.2}
    (w : (modulePullback B S hS g).obj M ⟶ (modulePullback B S hS g).obj N)
    {U U' : SmallEtale B S hS D.1} (c : U' ⟶ U)
    (t : M.val.obj (.op ((smallEtalePostcomp B S hS g hg).obj U))) :
    (etaleForm B S hS g hg w).val.app (.op U')
        (M.val.map ((smallEtalePostcomp B S hS g hg).map c).op t) =
      N.val.map ((smallEtalePostcomp B S hS g hg).map c).op
        ((etaleForm B S hS g hg w).val.app (.op U) t) := by
  rw [← etaleModulePullback_val_map_apply B S hS g hg M c t,
    ← etaleModulePullback_val_map_apply B S hS g hg N c
      ((etaleForm B S hS g hg w).val.app (.op U) t)]
  exact val_app_restrict B S hS (etaleForm B S hS g hg w) c t

/-! ### Inverting the reading of a section of an iterated inverse image -/

/-- The reading of a section of an iterated inverse image along two étale morphisms, over the
twice composed chart, inverted. -/
def etaleSect₂Inv {P Q A : AlgebraicSpaces B S hS} (c : P ⟶ Q) (hc : IsEtale B S hS c.hom)
    (g : Q ⟶ A) (hg : IsEtale B S hS g.hom) (M : Modules.{u, u} B S hS A.1 A.2)
    (U : SmallEtale B S hS P.1)
    (s : M.val.obj (.op ((smallEtalePostcomp B S hS g hg).obj
      ((smallEtalePostcomp B S hS c hc).obj U)))) :
    ((modulePullback B S hS c).obj ((modulePullback B S hS g).obj M)).val.obj (.op U) :=
  etaleSectInv B S hS c hc ((modulePullback B S hS g).obj M) U
    (etaleSectInv B S hS g hg M ((smallEtalePostcomp B S hS c hc).obj U) s)

/-- Reading a section of an iterated inverse image back and reading it again is the identity. -/
theorem etaleSect₂_etaleSect₂Inv {P Q A : AlgebraicSpaces B S hS} (c : P ⟶ Q)
    (hc : IsEtale B S hS c.hom) (g : Q ⟶ A) (hg : IsEtale B S hS g.hom)
    (M : Modules.{u, u} B S hS A.1 A.2) (U : SmallEtale B S hS P.1)
    (s : M.val.obj (.op ((smallEtalePostcomp B S hS g hg).obj
      ((smallEtalePostcomp B S hS c hc).obj U)))) :
    etaleSect₂ B S hS c hc g hg M U (etaleSect₂Inv B S hS c hc g hg M U s) = s :=
  (congrArg (etaleSect B S hS g hg M ((smallEtalePostcomp B S hS c hc).obj U))
      (etaleSect_etaleSectInv B S hS c hc ((modulePullback B S hS g).obj M) U
        (etaleSectInv B S hS g hg M ((smallEtalePostcomp B S hS c hc).obj U) s))).trans
    (etaleSect_etaleSectInv B S hS g hg M ((smallEtalePostcomp B S hS c hc).obj U) s)

variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-! ### Transport of sections against restriction along an equality of charts -/

/-- Transport of sections along an equality of charts undoes restriction along it.  The two
proofs of the equality are independent arguments, so that the statement applies when the two
sides of the equality have been written in two definitionally equal ways. -/
theorem eqToHom_val_map_eqToHom_of_eq {V₁ V₂ : SmallEtale B S hS X.1} (p q : V₁ = V₂)
    (M : Modules.{u, u} B S hS X.1 X.2) (z : M.val.obj (.op V₂)) :
    eqToHom (congrArg (fun V : SmallEtale B S hS X.1 => M.val.presheaf.obj (.op V)) q)
        (M.val.map (eqToHom p).op z) = z := by
  obtain rfl : p = q := rfl
  exact val_map_eqToHom_eqToHom B S hS p M z

/-- Restriction of sections along an equality of charts undoes the transport along it.  The two
proofs of the equality are independent arguments, as in
`AlgebraicGeometry.Space.QuasiCoherentDescent.eqToHom_val_map_eqToHom_of_eq`. -/
theorem val_map_eqToHom_eqToHom_of_eq {V₁ V₂ : SmallEtale B S hS X.1} (p q : V₁ = V₂)
    (M : Modules.{u, u} B S hS X.1 X.2) (t : M.val.obj (.op V₁)) :
    M.val.map (eqToHom p).op
        (eqToHom (congrArg (fun V : SmallEtale B S hS X.1 =>
          M.val.presheaf.obj (.op V)) q) t) = t := by
  obtain rfl : p = q := rfl
  exact eqToHom_val_map_eqToHom B S hS p M t

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
