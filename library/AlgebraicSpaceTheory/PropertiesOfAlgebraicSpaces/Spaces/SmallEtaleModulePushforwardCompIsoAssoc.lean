/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePushforwardCompIsoAssoc.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompTransport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCoherence

/-!
# Associativity of the composition comparisons of Stacks 03LU, unconditionally

For a composable pair `f : X ⟶ Y`, `g : Y ⟶ Z` of morphisms of algebraic spaces, Stacks 03LU
provides the comparisons `f_* ∘ g_* ≅ (f ≫ g)_*` of direct images and `g^* ∘ f^* ≅ (f ≫ g)^*` of
inverse images of `𝒪`-modules.  For three composable morphisms each comparison can be applied in
two orders, and this file proves that the two agree — for the direct images from the cocycle law
`AlgebraicGeometry.Space.pushforwardModulesCompAt_assoc` at the morphisms of ringed topoi of
Stacks 03G8, and for the inverse images as its adjoint mate.

These were the hypotheses `AlgebraicGeometry.Space.ModulePushforwardCoherence.assoc` and
`AlgebraicGeometry.Space.ModulePullbackCompIsoAssoc`; both are now theorems.

## Main results

* `AlgebraicGeometry.Space.modulePushforwardCompIso_assoc`: **the associativity coherence of
  `AlgebraicGeometry.Space.modulePushforwardCompIso`**, which is the `assoc` field of
  `AlgebraicGeometry.Space.ModulePushforwardCoherence`.
* `AlgebraicGeometry.Space.modulePullbackCompIso_assoc` and
  `AlgebraicGeometry.Space.modulePullbackCompIsoAssoc`: **the associativity coherence of
  `AlgebraicGeometry.Space.modulePullbackCompIso`**, in the whiskered form and in the form of
  the predicate `AlgebraicGeometry.Space.ModulePullbackCompIsoAssoc`, so that the reindexing
  calculus of
  `PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleModulePullbackAssoc.lean` becomes
  available with no hypothesis.
* `AlgebraicGeometry.Space.modulePullbackTriangle_assoc` and
  `AlgebraicGeometry.Space.modulePullbackTriangle_inv_app_assoc`: the same coherence for
  composites presented as single morphisms, which is the form a consumer indexed by a category
  of test objects needs, at the level of isomorphisms of functors and at a single module.
* `CategoryTheory.Functor.cocycle_iso_of_app` and
  `CategoryTheory.Functor.cocycle_app_of_iso`: the associativity cocycle law for a triple of
  composition comparisons, passing between its form at a single object and its form as an
  equality of isomorphisms of functors.

## Implementation notes

Everything here is stated and proved **at the level of isomorphisms of functors**, and the
passage to a single module is isolated in the two general lemmas
`CategoryTheory.Functor.cocycle_iso_of_app` and `CategoryTheory.Functor.cocycle_app_of_iso`.
This is what makes the proofs go through, and the reason is the one recorded in the
implementation notes of
`PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleModulePushforwardCompTransport.lean`:
`AlgebraicGeometry.Space.modulePushforwardCompIso` differs from the comparison at the morphisms
of ringed topoi by transports along
`AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward`, an equality of functors, and
`eqToHom` is `Eq.mpr`-based, so every spelling that puts those transports into a composition of
*morphisms* sends the elaborator into a reduction of
`AlgebraicGeometry.Space.modulePushforward` that does not terminate.  At the level of
isomorphisms nothing is projected and the transports are never reduced.

A second obstruction, also recorded there, is that the two comparisons are stated in two
spellings of one category of modules: `AlgebraicGeometry.Space.Modules` presents the structure
ring sheaf as `AlgebraicGeometry.RingedSite.ringSheaf` of the small étale ringed *site*, while
`DCAG.Sheaves.RingedToposModules.pushforwardModules` presents it as
`DCAG.SheafOfModules.Tensor.ringSheaf` of the small étale ringed *topos*.  Reconciling the two
across a composition of morphisms is again a
nonterminating reduction, but reconciling them once at an equality of *functors* is cheap, and
that is what `AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward'` and
`AlgebraicGeometry.Space.modulePushforwardCompIso_eq_compIsoCongr'` do: they are the two inputs
restated in the `AlgebraicGeometry.Space.Modules` spelling, after which the transport law
applies with no reduction at all.  No raised heartbeat budget and no `set_option` is needed.

Associativity of composition in `AlgebraicGeometry.AlgebraicSpaces` holds by definitional
unfolding, so `(f ≫ g) ≫ h` and `f ≫ g ≫ h` are the same morphism; the two spellings of the
triple composite are nevertheless not syntactically equal, and
`AlgebraicGeometry.Space.modulePushforwardCompIso_eq_compIsoCongr_assoc` fixes the right-hand
one once so that the two halves of the cocycle law share a single transport.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Functor

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {A₀ : Type u₀} {A₁ : Type u₁} {A₂ : Type u₂} {A₃ : Type u₃}
  [Category.{v₀} A₀] [Category.{v₁} A₁] [Category.{v₂} A₂] [Category.{v₃} A₃]

/-- The associativity cocycle law for three composition comparisons, read as an equality of
isomorphisms of functors: the two ways of comparing `p ⋙ q ⋙ r` with `pqr` agree. -/
theorem cocycle_iso_of_app {p : A₀ ⥤ A₁} {q : A₁ ⥤ A₂} {r : A₂ ⥤ A₃} {pq : A₀ ⥤ A₂}
    {qr : A₁ ⥤ A₃} {pqr : A₀ ⥤ A₃} (P : p ⋙ q ≅ pq) (Q : q ⋙ r ≅ qr) (PQ : pq ⋙ r ≅ pqr)
    (QR : p ⋙ qr ≅ pqr)
    (hcoc : ∀ N, r.map (P.hom.app N) ≫ PQ.hom.app N = Q.hom.app (p.obj N) ≫ QR.hom.app N) :
    isoWhiskerLeft p Q ≪≫ QR = (associator p q r).symm ≪≫ isoWhiskerRight P r ≪≫ PQ := by
  ext N
  simpa using (hcoc N).symm

/-- The associativity cocycle law for three composition comparisons, read at a single object.
This is the converse of `CategoryTheory.Functor.cocycle_iso_of_app`. -/
theorem cocycle_app_of_iso {p : A₀ ⥤ A₁} {q : A₁ ⥤ A₂} {r : A₂ ⥤ A₃} {pq : A₀ ⥤ A₂}
    {qr : A₁ ⥤ A₃} {pqr : A₀ ⥤ A₃} (P : p ⋙ q ≅ pq) (Q : q ⋙ r ≅ qr) (PQ : pq ⋙ r ≅ pqr)
    (QR : p ⋙ qr ≅ pqr)
    (h : isoWhiskerLeft p Q ≪≫ QR = (associator p q r).symm ≪≫ isoWhiskerRight P r ≪≫ PQ)
    (N : A₀) :
    r.map ((P.app N).hom) ≫ (PQ.app N).hom = Q.hom.app (p.obj N) ≫ (QR.app N).hom := by
  have key := NatTrans.congr_app (congrArg Iso.hom h) N
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.symm_hom, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Category.id_comp] at key
  simpa only [Iso.app_hom] using key.symm

/-- Transporting three composition comparisons along equalities of functors preserves the
associativity cocycle law, read as an equality of isomorphisms of functors. -/
theorem compIsoCongr_cocycle_iso {p p' : A₀ ⥤ A₁} {q q' : A₁ ⥤ A₂} {r r' : A₂ ⥤ A₃}
    {pq pq' : A₀ ⥤ A₂} {qr qr' : A₁ ⥤ A₃} {pqr pqr' : A₀ ⥤ A₃} (hp : p = p') (hq : q = q')
    (hr : r = r') (hpq : pq = pq') (hqr : qr = qr') (hpqr : pqr = pqr') (P : p ⋙ q ≅ pq)
    (Q : q ⋙ r ≅ qr) (PQ : pq ⋙ r ≅ pqr) (QR : p ⋙ qr ≅ pqr)
    (hcoc : isoWhiskerLeft p Q ≪≫ QR =
      (associator p q r).symm ≪≫ isoWhiskerRight P r ≪≫ PQ) :
    isoWhiskerLeft p' (compIsoCongr hq hr hqr Q) ≪≫ compIsoCongr hp hqr hpqr QR =
      (associator p' q' r').symm ≪≫ isoWhiskerRight (compIsoCongr hp hq hpq P) r' ≪≫
        compIsoCongr hpq hr hpqr PQ := by
  subst hp
  subst hq
  subst hr
  subst hpq
  subst hqr
  subst hpqr
  simpa [compIsoCongr] using hcoc

/-- **The associativity cocycle law survives a transport along equalities of functors**, stated
for comparisons that are merely *known to be* such transports.  This is the form in which the
coherence of a comparison defined elsewhere is obtained: the four equalities `hP`, `hQ`, `hPQ`,
`hQR` identify the comparisons with transported ones, and nothing about them is reduced. -/
theorem cocycle_iso_of_eq_compIsoCongr {p p' : A₀ ⥤ A₁} {q q' : A₁ ⥤ A₂} {r r' : A₂ ⥤ A₃}
    {pq pq' : A₀ ⥤ A₂} {qr qr' : A₁ ⥤ A₃} {pqr pqr' : A₀ ⥤ A₃} (hp : p = p') (hq : q = q')
    (hr : r = r') (hpq : pq = pq') (hqr : qr = qr') (hpqr : pqr = pqr') {P : p ⋙ q ≅ pq}
    {Q : q ⋙ r ≅ qr} {PQ : pq ⋙ r ≅ pqr} {QR : p ⋙ qr ≅ pqr} {P' : p' ⋙ q' ≅ pq'}
    {Q' : q' ⋙ r' ≅ qr'} {PQ' : pq' ⋙ r' ≅ pqr'} {QR' : p' ⋙ qr' ≅ pqr'}
    (hP : P' = compIsoCongr hp hq hpq P) (hQ : Q' = compIsoCongr hq hr hqr Q)
    (hPQ : PQ' = compIsoCongr hpq hr hpqr PQ) (hQR : QR' = compIsoCongr hp hqr hpqr QR)
    (hcoc : isoWhiskerLeft p Q ≪≫ QR =
      (associator p q r).symm ≪≫ isoWhiskerRight P r ≪≫ PQ) :
    isoWhiskerLeft p' Q' ≪≫ QR' =
      (associator p' q' r').symm ≪≫ isoWhiskerRight P' r' ≪≫ PQ' := by
  subst hP
  subst hQ
  subst hPQ
  subst hQR
  exact compIsoCongr_cocycle_iso hp hq hr hpq hqr hpqr P Q PQ QR hcoc

end CategoryTheory.Functor

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {W X Y Z : AlgebraicSpaces B S hS}

/-! ### The two inputs, restated in the `AlgebraicGeometry.Space.Modules` spelling -/

/-- `AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward` read as an equality in the
category `AlgebraicGeometry.Space.Modules`, whose structure ring sheaf is that of the small
étale ringed *site*.  The two spellings of that category are definitionally equal, and
reconciling them once here is what keeps the comparisons below from being reduced. -/
theorem pushforwardModules_eq_modulePushforward' (f : X ⟶ Y) :
    @Eq (Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS Y.1 Y.2)
      (smallEtaleRingedToposHom B S hS f).pushforwardModules (modulePushforward B S hS f) :=
  pushforwardModules_eq_modulePushforward B S hS f

/-- `AlgebraicGeometry.Space.modulePushforwardCompIso_eq_compIsoCongr` with its three transports
read through `AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward'`. -/
theorem modulePushforwardCompIso_eq_compIsoCongr' (f : X ⟶ Y) (g : Y ⟶ Z) :
    modulePushforwardCompIso B S hS f g =
      Functor.compIsoCongr (pushforwardModules_eq_modulePushforward' B S hS f)
        (pushforwardModules_eq_modulePushforward' B S hS g)
        (pushforwardModules_eq_modulePushforward' B S hS (f ≫ g))
        (pushforwardModulesCompAt B S hS f g) :=
  modulePushforwardCompIso_eq_compIsoCongr B S hS f g

/-- `AlgebraicGeometry.Space.modulePushforwardCompIso_eq_compIsoCongr'` for a composite whose
first factor is itself a composite, with the triple composite spelled `f ≫ g ≫ h`.  Fixing that
spelling is what lets the two halves of the cocycle law share one transport. -/
theorem modulePushforwardCompIso_eq_compIsoCongr_assoc (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    modulePushforwardCompIso B S hS (f ≫ g) h =
      Functor.compIsoCongr (pushforwardModules_eq_modulePushforward' B S hS (f ≫ g))
        (pushforwardModules_eq_modulePushforward' B S hS h)
        (pushforwardModules_eq_modulePushforward' B S hS (f ≫ g ≫ h))
        (pushforwardModulesCompAt B S hS (f ≫ g) h) :=
  modulePushforwardCompIso_eq_compIsoCongr' B S hS (f ≫ g) h

/-! ### The associativity coherence of the direct-image comparison -/

/-- **Stacks 03LU, associativity of the composition comparison for direct images.**  For three
composable morphisms `f : W ⟶ X`, `g : X ⟶ Y`, `h : Y ⟶ Z` of algebraic spaces the two ways of
comparing `f_* ∘ g_* ∘ h_*` with `(f ≫ g ≫ h)_*` agree.

This is the `assoc` field of `AlgebraicGeometry.Space.ModulePushforwardCoherence`, so it is no
longer a hypothesis.  It is the cocycle law at the morphisms of ringed topoi of Stacks 03G8,
`AlgebraicGeometry.Space.pushforwardModulesCompAt_assoc`, transported along the identifications
of the two direct images. -/
@[stacks 03LU "the associativity of the composition comparison for direct images"]
theorem modulePushforwardCompIso_assoc (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    isoWhiskerLeft (modulePushforward B S hS f) (modulePushforwardCompIso B S hS g h) ≪≫
        modulePushforwardCompIso B S hS f (g ≫ h) =
      (associator (modulePushforward B S hS f) (modulePushforward B S hS g)
          (modulePushforward B S hS h)).symm ≪≫
        isoWhiskerRight (modulePushforwardCompIso B S hS f g)
          (modulePushforward B S hS h) ≪≫
        modulePushforwardCompIso B S hS (f ≫ g) h :=
  Functor.cocycle_iso_of_eq_compIsoCongr
    (pushforwardModules_eq_modulePushforward' B S hS f)
    (pushforwardModules_eq_modulePushforward' B S hS g)
    (pushforwardModules_eq_modulePushforward' B S hS h)
    (pushforwardModules_eq_modulePushforward' B S hS (f ≫ g))
    (pushforwardModules_eq_modulePushforward' B S hS (g ≫ h))
    (pushforwardModules_eq_modulePushforward' B S hS (f ≫ g ≫ h))
    (modulePushforwardCompIso_eq_compIsoCongr' B S hS f g)
    (modulePushforwardCompIso_eq_compIsoCongr' B S hS g h)
    (modulePushforwardCompIso_eq_compIsoCongr_assoc B S hS f g h)
    (modulePushforwardCompIso_eq_compIsoCongr' B S hS f (g ≫ h))
    (Functor.cocycle_iso_of_app (pushforwardModulesCompAt B S hS f g)
      (pushforwardModulesCompAt B S hS g h) (pushforwardModulesCompAt B S hS (f ≫ g) h)
      (pushforwardModulesCompAt B S hS f (g ≫ h))
      (pushforwardModulesCompAt_assoc B S hS f g h))

/-! ### The associativity coherence of the inverse-image comparison -/

/-- **Stacks 03LU, associativity of the composition comparison for inverse images.**  For three
composable morphisms `f : W ⟶ X`, `g : X ⟶ Y`, `h : Y ⟶ Z` of algebraic spaces the two ways of
comparing `h^* ∘ g^* ∘ f^*` with `(f ≫ g ≫ h)^*` agree.

It is the adjoint mate of `AlgebraicGeometry.Space.modulePushforwardCompIso_assoc`: the
comparison of inverse images is the comparison of left adjoints induced by the comparison of
direct images, and such an induced comparison inherits the coherence. -/
theorem modulePullbackCompIso_assoc (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    isoWhiskerLeft (modulePullback B S hS h) (modulePullbackCompIso B S hS f g) ≪≫
        modulePullbackCompIso B S hS (f ≫ g) h =
      (associator (modulePullback B S hS h) (modulePullback B S hS g)
          (modulePullback B S hS f)).symm ≪≫
        isoWhiskerRight (modulePullbackCompIso B S hS g h) (modulePullback B S hS f) ≪≫
        modulePullbackCompIso B S hS f (g ≫ h) := by
  simp only [modulePullbackCompIso_eq_leftAdjointCompIso]
  exact
    Adjunction.leftAdjointCompIso_assoc (modulePullbackAdjunction B S hS h)
      (modulePullbackAdjunction B S hS g) (modulePullbackAdjunction B S hS f)
      (modulePullbackAdjunction B S hS (g ≫ h)) (modulePullbackAdjunction B S hS (f ≫ g))
      (modulePullbackAdjunction B S hS (f ≫ g ≫ h))
      (modulePushforwardCompIso B S hS g h) (modulePushforwardCompIso B S hS f g)
      (modulePushforwardCompIso B S hS (f ≫ g) h)
      (modulePushforwardCompIso B S hS f (g ≫ h)) (modulePushforwardCompIso_assoc B S hS f g h)

/-- The associativity coherence of the comparison of inverse images, in the form of the
predicate `AlgebraicGeometry.Space.ModulePullbackCompIsoAssoc`.  The reindexing calculus of
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleModulePullbackAssoc.lean`
is therefore available
with no hypothesis. -/
theorem modulePullbackCompIsoAssoc : ModulePullbackCompIsoAssoc B S hS where
  hom_app f g h M := Functor.cocycle_app_of_iso _ _ _ _ (modulePullbackCompIso_assoc B S hS f g h) M

/-! ### The coherence for composites presented as single morphisms -/

/-- **The comparison of inverse images along composites is compatible with composition.**  For
`f : W ⟶ X`, `g : X ⟶ Y` and `p : Y ⟶ Z`, breaking the inverse image along the triple composite
into three steps through `f ≫ g` or through `g ≫ p` gives the same comparison.

This is `AlgebraicGeometry.Space.ModulePushforwardCoherence.modulePullbackTriangle_comp` with
its hypothesis discharged. -/
theorem modulePullbackTriangle_assoc
    {f : W ⟶ X} {g : X ⟶ Y} {p : Y ⟶ Z} {k : W ⟶ Y} {q : X ⟶ Z} {r : W ⟶ Z}
    (hk : f ≫ g = k) (hq : g ≫ p = q) (hr : f ≫ q = r) (hkr : k ≫ p = r) :
    modulePullbackTriangle B S hS hkr ≪≫
        isoWhiskerLeft (modulePullback B S hS p) (modulePullbackTriangle B S hS hk) =
      modulePullbackTriangle B S hS hr ≪≫
        isoWhiskerRight (modulePullbackTriangle B S hS hq) (modulePullback B S hS f) ≪≫
        associator (modulePullback B S hS p) (modulePullback B S hS g)
          (modulePullback B S hS f) := by
  subst hk
  subst hq
  have hE : modulePullbackTriangle B S hS hr =
      eqToIso (congrArg (modulePullback B S hS) hkr.symm) ≪≫
        (modulePullbackCompIso B S hS f (g ≫ p)).symm := rfl
  rw [modulePullbackTriangle_eq hkr, hE, modulePullbackTriangle_rfl,
    modulePullbackTriangle_rfl, Iso.trans_assoc, Iso.trans_assoc]
  refine congrArg (fun t ↦ eqToIso (congrArg (modulePullback B S hS) hkr.symm) ≪≫ t) ?_
  have key := modulePullbackCompIso_assoc B S hS f g p
  rw [← Iso.symm_eq_iff] at key
  simpa [Functor.isoWhiskerLeft_symm, Functor.isoWhiskerRight_symm] using key

/-- `AlgebraicGeometry.Space.modulePullbackTriangle_assoc` at a single module, on the
splitting comparisons. -/
theorem modulePullbackTriangle_inv_app_assoc
    {f : W ⟶ X} {g : X ⟶ Y} {p : Y ⟶ Z} {k : W ⟶ Y} {q : X ⟶ Z} {r : W ⟶ Z}
    (hk : f ≫ g = k) (hq : g ≫ p = q) (hr : f ≫ q = r) (hkr : k ≫ p = r)
    (M : Modules.{u, u} B S hS Z.1 Z.2) :
    (modulePullback B S hS f).map ((modulePullbackTriangle B S hS hq).inv.app M) ≫
        (modulePullbackTriangle B S hS hr).inv.app M =
      (modulePullbackTriangle B S hS hk).inv.app ((modulePullback B S hS p).obj M) ≫
        (modulePullbackTriangle B S hS hkr).inv.app M := by
  have key := NatTrans.congr_app
    (congrArg Iso.inv (modulePullbackTriangle_assoc B S hS hk hq hr hkr)) M
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
    Functor.associator_inv_app, Category.id_comp, Category.assoc] at key
  exact key.symm

end AlgebraicGeometry.Space

end
