/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/TautologicalDatumBaseChangeSpec.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.Meromorphic.TorsionSections
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumBaseChange

/-!
# Base change of the tautological quotient of a projective bundle

Let `g : X' ⟶ X` be a morphism of schemes, `ℰ` a quasi-coherent sheaf on `X`, `ℰ'` one on `X'` and
`ℰ' ≅ g^* ℰ`. Write `π`, `π'` for the projections of `ℙ(ℰ)`, `ℙ(ℰ')` and `b : ℙ(ℰ') ⟶ ℙ(ℰ)`. The
isomorphism `b^* 𝒪(1) ≅ 𝒪(1)` carries the inverse image of the tautological quotient
`π^* ℰ ⟶ 𝒪(1)` to the tautological quotient `π'^* ℰ' ⟶ 𝒪(1)`.

## Main results

* `DCAG.RelativeProj.tautologicalDatumTwistBaseChangeIso_spec`: the statement above.
* `DCAG.RelativeProj.`
  `tautologicalDatum_baseChange_univ_comp_tautologicalDatumTwistBaseChangeIso_hom`: the same for the
  base change of the tautological datum.
* `DCAG.Modules.tautologicalBaseChange_general`: the statement for modules and quotients on
  arbitrary schemes.

## References

* [Stacks, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SymGraded
universe u

namespace DCAG.Modules

variable {P P' R R' B B' : Scheme.{u}}

/-- The inverse of the comparison of the inverse images under `g = f` is the comparison for `f = g`.
-/
theorem pullbackCongr_symm_inv {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) :
    (Scheme.Modules.pullbackCongr h.symm).inv = (Scheme.Modules.pullbackCongr h).hom := by
  subst h; rfl

/-- For a commutative square `b ≫ k = k' ≫ hh`, the comparison `b^* k^* ≅ k'^* hh^*` is natural. -/
theorem squareComp_naturality (b : P' ⟶ P) (k : P ⟶ R) (k' : P' ⟶ R') (hh : R' ⟶ R)
    (hbk : b ≫ k = k' ≫ hh) {M N : R.Modules} (f : M ⟶ N) :
    (Scheme.Modules.pullback b).map ((Scheme.Modules.pullback k).map f) ≫
        (Scheme.Modules.pullbackComp b k).hom.app N ≫
        (Scheme.Modules.pullbackCongr hbk).hom.app N ≫
        (Scheme.Modules.pullbackComp k' hh).inv.app N =
      (Scheme.Modules.pullbackComp b k).hom.app M ≫
        (Scheme.Modules.pullbackCongr hbk).hom.app M ≫
        (Scheme.Modules.pullbackComp k' hh).inv.app M ≫
        (Scheme.Modules.pullback k').map ((Scheme.Modules.pullback hh).map f) := by
  simpa using ((Scheme.Modules.pullbackComp b k).hom ≫ (Scheme.Modules.pullbackCongr hbk).hom ≫
    (Scheme.Modules.pullbackComp k' hh).inv).naturality f

/-- For `k' ≫ q = p`, the comparison `p^* ≅ k'^* q^*` is natural. -/
theorem congrComp_inv_naturality (k' : P' ⟶ R') (q : R' ⟶ B') (p : P' ⟶ B')
    (hq : k' ≫ q = p) {M N : B'.Modules} (f : M ⟶ N) :
    (Scheme.Modules.pullbackCongr hq).inv.app M ≫
        (Scheme.Modules.pullbackComp k' q).inv.app M ≫
        (Scheme.Modules.pullback k').map ((Scheme.Modules.pullback q).map f) =
      (Scheme.Modules.pullback p).map f ≫
        (Scheme.Modules.pullbackCongr hq).inv.app N ≫
        (Scheme.Modules.pullbackComp k' q).inv.app N := by
  simp

/-- The composite of four morphisms, followed by a fifth, with the brackets moved to the right. -/
theorem comp_assoc_right {C : Type*} [Category C] {A B₁ B₂ B₃ B₄ B₅ : C}
    (a : A ⟶ B₁) (b : B₁ ⟶ B₂) (c : B₂ ⟶ B₃) (d : B₃ ⟶ B₄) (u : B₄ ⟶ B₅) :
    (a ≫ b ≫ c ≫ d) ≫ u = a ≫ b ≫ c ≫ d ≫ u := by
  simp

/-- If `φ ≫ c = n ≫ w⁻¹ ≫ d` for isomorphisms, then `c ≫ d⁻¹ ≫ w = φ⁻¹ ≫ n`. -/
theorem flip_paste {C : Type*} [Category C] {A B₁ B₂ B₃ B₄ : C}
    (φ : B₁ ≅ A) (c : A ≅ B₂) (n : B₁ ≅ B₃) (w : B₄ ≅ B₃) (d : B₄ ≅ B₂)
    (H : φ.hom ≫ c.hom = n.hom ≫ w.inv ≫ d.hom) :
    c.hom ≫ d.inv ≫ w.hom = φ.inv ≫ n.hom := by
  rw [← cancel_epi φ.hom, reassoc_of% H]
  simp

/-- The equality of `DCAG.Modules.squarePaste_coherence`, solved for the comparisons of the outer
square. -/
theorem squarePaste_flip (b : P' ⟶ P) (k : P ⟶ R) (Q : R ⟶ B) (k' : P' ⟶ R')
    (hh : R' ⟶ R) (q : R' ⟶ B') (g : B' ⟶ B) (hbk : b ≫ k = k' ≫ hh)
    (hhQ : hh ≫ Q = q ≫ g) (π : P ⟶ B) (hk : k ≫ Q = π) (π' : P' ⟶ B')
    (hk' : k' ≫ q = π') (hb : b ≫ π = π' ≫ g) (M : B.Modules) :
    (Scheme.Modules.pullbackComp b π).hom.app M ≫
        (Scheme.Modules.pullbackCongr hb).hom.app M ≫
        (Scheme.Modules.pullbackComp π' g).inv.app M ≫
        (Scheme.Modules.pullbackCongr hk').inv.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackComp k' q).inv.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullback k').map ((Scheme.Modules.pullbackComp q g).hom.app M) ≫
        (Scheme.Modules.pullback k').map
          ((Scheme.Modules.pullbackCongr hhQ.symm).hom.app M) ≫
        (Scheme.Modules.pullback k').map ((Scheme.Modules.pullbackComp hh Q).inv.app M) =
      (Scheme.Modules.pullback b).map ((Scheme.Modules.pullbackCongr hk).inv.app M) ≫
        (Scheme.Modules.pullback b).map ((Scheme.Modules.pullbackComp k Q).inv.app M) ≫
        (Scheme.Modules.pullbackComp b k).hom.app ((Scheme.Modules.pullback Q).obj M) ≫
        (Scheme.Modules.pullbackCongr hbk).hom.app ((Scheme.Modules.pullback Q).obj M) ≫
        (Scheme.Modules.pullbackComp k' hh).inv.app ((Scheme.Modules.pullback Q).obj M) := by
  have hcs : (Scheme.Modules.pullbackCongr hhQ.symm).inv =
      (Scheme.Modules.pullbackCongr hhQ).hom := pullbackCongr_symm_inv hhQ
  have key := flip_paste
    ((Scheme.Modules.pullback b).mapIso
      ((Scheme.Modules.pullbackComp k Q).app M ≪≫ (Scheme.Modules.pullbackCongr hk).app M))
    ((Scheme.Modules.pullbackComp b π).app M ≪≫ (Scheme.Modules.pullbackCongr hb).app M)
    ((Scheme.Modules.pullbackComp b k).app ((Scheme.Modules.pullback Q).obj M) ≪≫
      (Scheme.Modules.pullbackCongr hbk).app ((Scheme.Modules.pullback Q).obj M) ≪≫
      ((Scheme.Modules.pullbackComp k' hh).app ((Scheme.Modules.pullback Q).obj M)).symm)
    ((Scheme.Modules.pullback k').mapIso
      ((Scheme.Modules.pullbackComp q g).app M ≪≫
        (Scheme.Modules.pullbackCongr hhQ.symm).app M ≪≫
        ((Scheme.Modules.pullbackComp hh Q).app M).symm))
    ((Scheme.Modules.pullbackComp k' q).app ((Scheme.Modules.pullback g).obj M) ≪≫
      (Scheme.Modules.pullbackCongr hk').app ((Scheme.Modules.pullback g).obj M) ≪≫
      (Scheme.Modules.pullbackComp π' g).app M)
    (by
      simpa [hcs] using
        squarePaste_coherence b k Q k' hh q g hbk hhQ π hk π' hk' hb M)
  simpa using key

/-- Let `b ≫ k = k' ≫ hh` and `hh ≫ Q = q ≫ g` be commutative squares of schemes, with `k ≫ Q = π`
and `k' ≫ q = π'`. Let `t : Q^* M ⟶ T` and `t' : q^* M' ⟶ T'` be morphisms of modules,
`e : g^* M ⟶ M'`, and let the isomorphism `hh^* T ≅ T'` carry `hh^* t` to `t'` along `e`. Then the
induced isomorphism `b^* k^* T ≅ k'^* T'` carries `b^* k^* t` to `k'^* t'` along `e`. -/
theorem tautologicalBaseChange_general
    (b : P' ⟶ P) (k : P ⟶ R) (k' : P' ⟶ R') (hh : R' ⟶ R)
    (Q : R ⟶ B) (q : R' ⟶ B') (g : B' ⟶ B) (π : P ⟶ B) (π' : P' ⟶ B')
    (hk : k ≫ Q = π) (hk' : k' ≫ q = π') (hbk : b ≫ k = k' ≫ hh)
    (hhQ : hh ≫ Q = q ≫ g) (hb : b ≫ π = π' ≫ g)
    {M : B.Modules} {M' : B'.Modules} (e : (Scheme.Modules.pullback g).obj M ⟶ M')
    {T : R.Modules} {T' : R'.Modules}
    (t : (Scheme.Modules.pullback Q).obj M ⟶ T)
    (t' : (Scheme.Modules.pullback q).obj M' ⟶ T')
    (sym : (Scheme.Modules.pullback hh).obj T ≅ T')
    (hsym :
      (((Scheme.Modules.pullbackComp q g).hom.app M ≫
            (Scheme.Modules.pullbackCongr hhQ.symm).hom.app M ≫
            (Scheme.Modules.pullbackComp hh Q).inv.app M) ≫
          (Scheme.Modules.pullback hh).map t) ≫ sym.hom =
      (Scheme.Modules.pullback q).map e ≫ t') :
    (Scheme.Modules.pullback b).map
          ((Scheme.Modules.pullbackCongr hk).inv.app M ≫
            (Scheme.Modules.pullbackComp k Q).inv.app M ≫
            (Scheme.Modules.pullback k).map t) ≫
        (Scheme.Modules.pullbackComp b k).hom.app T ≫
        (Scheme.Modules.pullbackCongr hbk).hom.app T ≫
        (Scheme.Modules.pullbackComp k' hh).inv.app T ≫
        (Scheme.Modules.pullback k').map sym.hom =
      (Scheme.Modules.pullbackComp b π).hom.app M ≫
        (Scheme.Modules.pullbackCongr hb).hom.app M ≫
        (Scheme.Modules.pullbackComp π' g).inv.app M ≫
        (Scheme.Modules.pullback π').map e ≫
        (Scheme.Modules.pullbackCongr hk').inv.app M' ≫
        (Scheme.Modules.pullbackComp k' q).inv.app M' ≫
        (Scheme.Modules.pullback k').map t' := by
  simp only [Category.assoc] at hsym
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    reassoc_of% (squareComp_naturality b k k' hh hbk t),
    ← reassoc_of% (squarePaste_flip b k Q k' hh q g hbk hhQ π hk π' hk' hb M),
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hsym,
    Functor.map_comp, reassoc_of% (congrComp_inv_naturality k' q π' hk' e)]

end DCAG.Modules

namespace DCAG.RelativeProj

variable {X X' : Scheme.{u}} (g : X' ⟶ X) (E : X.Modules) [E.IsQuasicoherent]
  (E' : X'.Modules) [E'.IsQuasicoherent] (hE : E' ≅ (Scheme.Modules.pullback g).obj E)

/-- The tautological quotient of `ℙ(ℱ)` is the inverse image of the tautological map on the relative
`Proj` of `Sym ℱ` under the isomorphism of the two presentations. -/
theorem tautologicalDatumUniv_eq {Z : Scheme.{u}} (F : Z.Modules) [F.IsQuasicoherent] :
    tautologicalDatumUniv F =
      (Scheme.Modules.pullbackCongr (bundlePresentationIso_inv_comp_toBase F)).inv.app F ≫
        (Scheme.Modules.pullbackComp (bundlePresentationIso F).inv
          (symGradedBundle F).toBase).inv.app F ≫
        (Scheme.Modules.pullback (bundlePresentationIso F).inv).map
          (DCAG.ProjectiveBundleSplitting.tautologicalMap F
            (isQuasicoherentPieces_of_isQuasicoherent F)) :=
  rfl

/-- The isomorphism `b^* 𝒪(1) ≅ 𝒪(1)` is the comparison of the inverse images for the two
presentations, followed by the inverse image of the isomorphism for the relative `Proj`. -/
theorem tautologicalDatumTwistBaseChangeIso_hom :
    (tautologicalDatumTwistBaseChangeIso g E E' hE).hom =
      (Scheme.Modules.pullbackComp (projectiveBundleBaseChange g E E' hE)
            (bundlePresentationIso E).inv).hom.app
          (DCAG.ProjectiveBundleSplitting.tautologicalTwist E
            (isQuasicoherentPieces_of_isQuasicoherent E)) ≫
        (Scheme.Modules.pullbackCongr
            (projectiveBundleBaseChange_comp_bundlePresentationIso_inv g E E' hE)).hom.app
          (DCAG.ProjectiveBundleSplitting.tautologicalTwist E
            (isQuasicoherentPieces_of_isQuasicoherent E)) ≫
        (Scheme.Modules.pullbackComp (bundlePresentationIso E').inv
            (DCAG.ProjectiveBundle.baseChangeHom g E
              (isQuasicoherentPieces_of_isQuasicoherent E) E'
              (isQuasicoherentPieces_of_isQuasicoherent E') hE)).inv.app
          (DCAG.ProjectiveBundleSplitting.tautologicalTwist E
            (isQuasicoherentPieces_of_isQuasicoherent E)) ≫
        (Scheme.Modules.pullback (bundlePresentationIso E').inv).map
          (symTwistBaseChangeIso g E E' hE).hom :=
  rfl

/-- The isomorphism `b^* 𝒪(1) ≅ 𝒪(1)` carries the inverse image of the tautological quotient of
`ℙ(ℰ)` to the tautological quotient of `ℙ(ℰ')`, for the comparison
`b^* π^* ℰ ≅ π'^* g^* ℰ ≅ π'^* ℰ'`. -/
theorem tautologicalDatumTwistBaseChangeIso_spec :
    (Scheme.Modules.pullback (projectiveBundleBaseChange g E E' hE)).map
          (tautologicalDatumUniv E) ≫
        (tautologicalDatumTwistBaseChangeIso g E E' hE).hom =
      (Scheme.Modules.pullbackComp (projectiveBundleBaseChange g E E' hE)
          (projectiveBundleToBase X E)).hom.app E ≫
        (Scheme.Modules.pullbackCongr
          (projectiveBundleBaseChange_comp_projectiveBundleToBase g E E' hE)).hom.app E ≫
        (Scheme.Modules.pullbackComp (projectiveBundleToBase X' E') g).inv.app E ≫
        (Scheme.Modules.pullback (projectiveBundleToBase X' E')).map hE.inv ≫
        tautologicalDatumUniv E' := by
  have h :=
    DCAG.Modules.tautologicalBaseChange_general
      (projectiveBundleBaseChange g E E' hE) (bundlePresentationIso E).inv
      (bundlePresentationIso E').inv
      (DCAG.ProjectiveBundle.baseChangeHom g E (isQuasicoherentPieces_of_isQuasicoherent E) E'
        (isQuasicoherentPieces_of_isQuasicoherent E') hE)
      (symGradedBundle E).toBase (symGradedBundle E').toBase g
      (projectiveBundleToBase X E) (projectiveBundleToBase X' E')
      (bundlePresentationIso_inv_comp_toBase E) (bundlePresentationIso_inv_comp_toBase E')
      (projectiveBundleBaseChange_comp_bundlePresentationIso_inv g E E' hE)
      (DCAG.ProjectiveBundle.baseChangeHom_toBase g E
        (isQuasicoherentPieces_of_isQuasicoherent E) E'
        (isQuasicoherentPieces_of_isQuasicoherent E') hE)
      (projectiveBundleBaseChange_comp_projectiveBundleToBase g E E' hE) hE.inv
      (DCAG.ProjectiveBundleSplitting.tautologicalMap E
        (isQuasicoherentPieces_of_isQuasicoherent E))
      (DCAG.ProjectiveBundleSplitting.tautologicalMap E'
        (isQuasicoherentPieces_of_isQuasicoherent E'))
      (symTwistBaseChangeIso g E E' hE) (symTwistBaseChangeIso_spec g E E' hE)
  rw [tautologicalDatumUniv_eq E, tautologicalDatumTwistBaseChangeIso_hom g E E' hE,
    tautologicalDatumUniv_eq E']
  exact h

/-- The statement of `DCAG.RelativeProj.tautologicalDatumTwistBaseChangeIso_spec` with the
isomorphism `DCAG.RelativeProj.tautologicalBaseChangeIso` of `b^* π^* ℰ` and `π'^* ℰ'`. -/
theorem tautologicalDatumTwistBaseChangeIso_spec' :
    (Scheme.Modules.pullback (projectiveBundleBaseChange g E E' hE)).map
          (tautologicalDatumUniv E) ≫
        (tautologicalDatumTwistBaseChangeIso g E E' hE).hom =
      (tautologicalBaseChangeIso g E E' hE).hom ≫ tautologicalDatumUniv E' :=
  (tautologicalDatumTwistBaseChangeIso_spec g E E' hE).trans
    (((congrArg (fun z ↦ z ≫ tautologicalDatumUniv E')
          (tautologicalBaseChangeIso_hom g E E' hE)).trans
        (DCAG.Modules.comp_assoc_right _ _ _ _ _)).symm)

/-- The base change of the tautological datum of `ℙ(ℰ)` is the tautological datum of `ℙ(ℰ')`: the
isomorphism of the twisting sheaves carries one quotient to the other. -/
theorem tautologicalDatum_baseChange_univ_comp_tautologicalDatumTwistBaseChangeIso_hom :
    ((tautologicalDatum E).baseChange g E E' hE).univ ≫
        (tautologicalDatumTwistBaseChangeIso g E E' hE).hom =
      (tautologicalDatum E').univ :=
  ((Category.assoc _ _ _).trans
    ((congrArg (fun w ↦ (tautologicalBaseChangeIso g E E' hE).inv ≫ w)
        (tautologicalDatumTwistBaseChangeIso_spec' g E E' hE)).trans
      (Iso.inv_hom_id_assoc _ _)))

end DCAG.RelativeProj
end
