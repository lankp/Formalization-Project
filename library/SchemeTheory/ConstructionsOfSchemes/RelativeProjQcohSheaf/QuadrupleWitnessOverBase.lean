/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/QuadrupleWitnessOverBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Representability
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineQuadrupleRoundTrip
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleWitness
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionPullback

/-!
# Strict equivalence of quadruples over equal morphisms

Let `𝒜` be a graded algebra on a scheme `S`. When quadruples on the members of a cover are compared
on the overlaps, they are quadruples over two morphisms to `S` that are equal but are not the same
expression. Here strict equivalence and the isomorphism of the invertible sheaves that it gives are
stated for quadruples `P` over `g` and `Q` over `g'` with `g = g'`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.StrictlyEquivalentOver`: strict
  equivalence of quadruples over equal morphisms.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.witnessOver`: the isomorphism of the
  invertible sheaves.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.pullbackWitness`: this isomorphism for the
  inverse images of two quadruples.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.witnessOver_trans`: the isomorphisms
  satisfy the cocycle condition.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.witnessOver_pullback`: the isomorphisms
  commute with inverse images.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.laurentPullback_tensorPowerOneIso`: the isomorphism
  `g^*(L^{⊗n}) ≅ (g^*L)^{⊗n}` is the identity for `n = 1`.

## References

* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NV](https://stacks.math.columbia.edu/tag/01NV)
-/

@[expose] public noncomputable section

open CategoryTheory

open AlgebraicGeometry DCAG.RingedSpace

open DCAG.SheafOfModules.TensorPower

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {T'' T' T S : Scheme.{u}}

/-! ### The comparison of the integral tensor powers in degree one -/

/-- Let `F` be a functor, `F(o) = l ≫ o₁` and `F(o') = l' ≫ o₁'` with isomorphisms `o`, `o'`, `o₁`,
`o₁'` and `l`. Then `l⁻¹ ≫ F(o ≫ b ≫ o'⁻¹) ≫ l' = o₁ ≫ F(b) ≫ o₁'⁻¹`. -/
private theorem map_conj_cancel {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B A' B' : C} {A₁ A₁' : D} (o : A ≅ B) (o' : A' ≅ B') (b : B ⟶ B')
    {l : F.obj A ⟶ A₁} (hl : IsIso l) (l' : F.obj A' ⟶ A₁') (o₁ : A₁ ≅ F.obj B)
    (o₁' : A₁' ≅ F.obj B') (h : F.map o.hom = l ≫ o₁.hom) (h' : F.map o'.hom = l' ≫ o₁'.hom) :
    inv l ≫ F.map (o.hom ≫ b ≫ o'.inv) ≫ l' = o₁.hom ≫ F.map b ≫ o₁'.inv := by
  have h'' : F.map o'.inv ≫ l' = o₁'.inv := by
    rw [(Iso.eq_comp_inv o₁').mpr h'.symm, ← Category.assoc, ← F.map_comp, o'.inv_hom_id,
      F.map_id, Category.id_comp]
  rw [IsIso.inv_comp_eq, F.map_comp, F.map_comp, h, Category.assoc, Category.assoc,
    Category.assoc, h'']

/-- For `n = 1` the isomorphism `g^*(L^{⊗n}) ≅ (g^*L)^{⊗n}` is the identity of `g^*L`, under the
identifications of the first tensor powers with the sheaves. -/
theorem laurentPullback_tensorPowerOneIso (g : T' ⟶ T)
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L] :
    (pullbackFunctor (ringedSpaceHom g)).map
        (tensorPowerOneIso T.toRingedSpace.presheaf (isSheafStruct T) L).hom =
      laurentPullback g L 1 ≫
        (tensorPowerOneIso T'.toRingedSpace.presheaf (isSheafStruct T')
          ((pullbackFunctor (ringedSpaceHom g)).obj L)).hom :=
  map_tensorPowerOneIso_tensorPowerComparison T.toRingedSpace.presheaf (isSheafStruct T)
    T'.toRingedSpace.presheaf (isSheafStruct T') (pullbackFunctor (ringedSpaceHom g)) L
    (DCAG.TensorPowerPullback.pullbackTensorator (ringedSpaceHom g))
    (DCAG.TensorPowerPullback.pullbackUnitSheafIso (ringedSpaceHom g))
    (DCAG.TensorPowerPullback.isLeftUnital_pullback (ringedSpaceHom g))

/-- Let `b : L ⟶ L'`. The morphism of the first tensor powers on the inverse images given by `b` is
`g^*b`, under the identifications of the first tensor powers with the sheaves. -/
theorem laurentTransport_tensorPowerOneIso (g : T' ⟶ T)
    (L L' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L']
    (b : L ⟶ L') :
    laurentTransport g L L' 1 1
        ((tensorPowerOneIso T.toRingedSpace.presheaf (isSheafStruct T) L).hom ≫ b ≫
          (tensorPowerOneIso T.toRingedSpace.presheaf (isSheafStruct T) L').inv) =
      (tensorPowerOneIso T'.toRingedSpace.presheaf (isSheafStruct T')
            ((pullbackFunctor (ringedSpaceHom g)).obj L)).hom ≫
        (pullbackFunctor (ringedSpaceHom g)).map b ≫
          (tensorPowerOneIso T'.toRingedSpace.presheaf (isSheafStruct T')
            ((pullbackFunctor (ringedSpaceHom g)).obj L')).inv :=
  map_conj_cancel (pullbackFunctor (ringedSpaceHom g))
    (tensorPowerOneIso T.toRingedSpace.presheaf (isSheafStruct T) L)
    (tensorPowerOneIso T.toRingedSpace.presheaf (isSheafStruct T) L') b
    (isIso_laurentPullback g L 1) (laurentPullback g L' 1)
    (tensorPowerOneIso T'.toRingedSpace.presheaf (isSheafStruct T')
      ((pullbackFunctor (ringedSpaceHom g)).obj L))
    (tensorPowerOneIso T'.toRingedSpace.presheaf (isSheafStruct T')
      ((pullbackFunctor (ringedSpaceHom g)).obj L'))
    (laurentPullback_tensorPowerOneIso g L) (laurentPullback_tensorPowerOneIso g L')

namespace Quadruple

variable {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}

/-! ### The canonical comparison and a further pullback -/

/-- The isomorphism of the invertible sheaves given by a strict equivalence commutes with inverse
images. -/
theorem witness_pullback {f : T ⟶ S}
    {P Q : Quadruple f A d} (h : StrictlyEquivalent P Q) (g : T' ⟶ T)
    (h' : StrictlyEquivalent (P.pullback g) (Q.pullback g)) :
    witness h' = (pullbackFunctor (ringedSpaceHom g)).mapIso (witness h) :=
  witness_eq h' (γ := laurentPullbackIso g (laurentWitness h))
    (by
      change laurentTransport g P.L Q.L 1 1 ((laurentWitness h).hom.app 1) = _
      rw [laurentWitness_app_one h]
      exact laurentTransport_tensorPowerOneIso g P.L Q.L (witness h).hom)
    fun n ↦ Twisting.pullbackApp_comp_laurentTransport_of_app P.twisting Q.twisting g n
      ((laurentWitness h).hom.app n) (twisting_app_comp_laurentWitness h n)

/-! ### The transport along an equality of base morphisms, on the data of a quadruple -/

/-- The transport of a quadruple along `g = g` is the quadruple. -/
@[simp] theorem congrBase_rfl {g : T ⟶ S} (P : Quadruple g A d) :
    congrBase (rfl : g = g) P = P :=
  congrBase_eq rfl P P rfl HEq.rfl

/-- The transport of a quadruple along an equality of morphisms has the same invertible sheaf. -/
theorem congrBase_L {g g' : T ⟶ S} (h : g = g') (P : Quadruple g A d) :
    (congrBase h P).L = P.L := by
  subst h
  rfl

/-- The isomorphism of the invertible sheaf of the transport of a quadruple with that of the
quadruple. -/
def congrBaseLIso {g g' : T ⟶ S} (h : g = g') (P : Quadruple g A d) :
    (congrBase h P).L ≅ P.L :=
  eqToIso (congrBase_L h P)

/-- For the equality `g = g` this isomorphism is the identity. -/
@[simp] theorem congrBaseLIso_rfl {g : T ⟶ S} (P : Quadruple g A d) :
    congrBaseLIso (rfl : g = g) P = Iso.refl P.L :=
  eqToIso_refl (congrBase_L (rfl : g = g) P)

/-! ### Strict equivalence over equal base morphisms -/

/-- Quadruples `P` over `g` and `Q` over `g'` with `g = g'` are strictly equivalent if the transport
of `P` to `g'` is strictly equivalent to `Q`. -/
def StrictlyEquivalentOver {g g' : T ⟶ S} (h : g = g') (P : Quadruple g A d)
    (Q : Quadruple g' A d) : Prop :=
  StrictlyEquivalent (congrBase h P) Q

/-- For the equality `g = g` this is strict equivalence. -/
theorem strictlyEquivalentOver_rfl_iff {g : T ⟶ S} (P Q : Quadruple g A d) :
    StrictlyEquivalentOver (rfl : g = g) P Q ↔ StrictlyEquivalent P Q := by
  rw [StrictlyEquivalentOver, congrBase_rfl]

/-- Strict equivalence over equal morphisms is transitive. -/
theorem StrictlyEquivalentOver.trans {g g' g'' : T ⟶ S} {h : g = g'} {h' : g' = g''}
    {P : Quadruple g A d} {Q : Quadruple g' A d} {R : Quadruple g'' A d}
    (e : StrictlyEquivalentOver h P Q) (e' : StrictlyEquivalentOver h' Q R) :
    StrictlyEquivalentOver (h.trans h') P R := by
  subst h'
  subst h
  exact strictlyEquivalent_equivalence.trans e e'

/-! ### The canonical comparison and its three laws -/

/-- The isomorphism of the invertible sheaves of two quadruples that are strictly equivalent over
equal morphisms. -/
def witnessOver {g g' : T ⟶ S} {h : g = g'} {P : Quadruple g A d} {Q : Quadruple g' A d}
    (e : StrictlyEquivalentOver h P Q) : P.L ≅ Q.L :=
  (congrBaseLIso h P).symm ≪≫ witness e

/-- For the equality `g = g` this is the isomorphism given by the strict equivalence. -/
theorem witnessOver_rfl {g : T ⟶ S} {P Q : Quadruple g A d}
    (e : StrictlyEquivalentOver (rfl : g = g) P Q) :
    witnessOver e = witness ((strictlyEquivalentOver_rfl_iff P Q).mp e) := by
  rw [witnessOver, congrBaseLIso_rfl]
  exact Iso.ext (Category.id_comp _)

/-- The isomorphisms of the invertible sheaves of three quadruples that are strictly equivalent over
equal morphisms satisfy the cocycle condition. -/
theorem witnessOver_trans {g g' g'' : T ⟶ S} {h : g = g'} {h' : g' = g''}
    {P : Quadruple g A d} {Q : Quadruple g' A d} {R : Quadruple g'' A d}
    (e : StrictlyEquivalentOver h P Q) (e' : StrictlyEquivalentOver h' Q R)
    (e'' : StrictlyEquivalentOver (h.trans h') P R) :
    witnessOver e ≪≫ witnessOver e' = witnessOver e'' := by
  subst h'
  subst h
  rw [witnessOver_rfl, witnessOver_rfl, witnessOver_rfl]
  exact witness_trans _ _ _

/-! ### The chart situation: two quadruples pulled back to a common test scheme -/

/-- Strict equivalence over equal morphisms is preserved by inverse images. -/
theorem StrictlyEquivalentOver.pullback {g g' : T ⟶ S} {h : g = g'} {P : Quadruple g A d}
    {Q : Quadruple g' A d} (e : StrictlyEquivalentOver h P Q) (c : T' ⟶ T) :
    StrictlyEquivalentOver (congrArg (fun z ↦ c ≫ z) h) (P.pullback c) (Q.pullback c) := by
  subst h
  exact StrictlyEquivalent.pullback e c

/-- The isomorphism of the invertible sheaves of two quadruples that are strictly equivalent over
equal morphisms commutes with inverse images. -/
theorem witnessOver_pullback {g g' : T ⟶ S} {h : g = g'} {P : Quadruple g A d}
    {Q : Quadruple g' A d} (e : StrictlyEquivalentOver h P Q) {c : T' ⟶ T}
    {h' : c ≫ g = c ≫ g'}
    (e' : StrictlyEquivalentOver h' (P.pullback c) (Q.pullback c)) :
    witnessOver e' = (pullbackFunctor (ringedSpaceHom c)).mapIso (witnessOver e) := by
  subst h
  refine (witnessOver_rfl e').trans ?_
  refine (witness_pullback ((strictlyEquivalentOver_rfl_iff P Q).mp e) c _).trans ?_
  exact congrArg (pullbackFunctor (ringedSpaceHom c)).mapIso (witnessOver_rfl e).symm

/-- Let `P` and `P'` be quadruples over `f : T ⟶ S` and `f' : T' ⟶ S`, and let `a : W ⟶ T` and
`b : W ⟶ T'` with `a ≫ f = b ≫ f'`. If the inverse images of `P` and `P'` on `W` are strictly
equivalent, this is the isomorphism `a^*L ≅ b^*L'` of the inverse images of their invertible
sheaves. -/
def pullbackWitness {f : T ⟶ S} {f' : T' ⟶ S} {a : T'' ⟶ T} {b : T'' ⟶ T'}
    {h : a ≫ f = b ≫ f'} {P : Quadruple f A d} {P' : Quadruple f' A d}
    (e : StrictlyEquivalentOver h (P.pullback a) (P'.pullback b)) :
    (pullbackFunctor (ringedSpaceHom a)).obj P.L ≅
      (pullbackFunctor (ringedSpaceHom b)).obj P'.L :=
  witnessOver e

/-- The isomorphisms of the inverse images of the invertible sheaves of three quadruples satisfy the
cocycle condition. -/
theorem pullbackWitness_trans {T₃ : Scheme.{u}} {f : T ⟶ S} {f' : T' ⟶ S} {f'' : T₃ ⟶ S}
    {a : T'' ⟶ T} {b : T'' ⟶ T'} {c : T'' ⟶ T₃}
    {h : a ≫ f = b ≫ f'} {h' : b ≫ f' = c ≫ f''}
    {P : Quadruple f A d} {P' : Quadruple f' A d} {P'' : Quadruple f'' A d}
    (e : StrictlyEquivalentOver h (P.pullback a) (P'.pullback b))
    (e' : StrictlyEquivalentOver h' (P'.pullback b) (P''.pullback c))
    (e'' : StrictlyEquivalentOver (h.trans h') (P.pullback a) (P''.pullback c)) :
    pullbackWitness e ≪≫ pullbackWitness e' = pullbackWitness e'' :=
  witnessOver_trans e e' e''

end Quadruple

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
