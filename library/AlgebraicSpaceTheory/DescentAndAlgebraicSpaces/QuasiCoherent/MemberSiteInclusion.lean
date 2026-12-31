/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberSiteCompatibleFamily.lean
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberSiteInducedCovering.lean
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberSiteSheafCondition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FullnessViaSigmaSite

/-!
# Sheaves on the site of the charts of étale morphisms

Let `fᵢ : Yᵢ ⟶ X` be étale morphisms of algebraic spaces. The site of their charts has as objects
the étale charts of the `Yᵢ` and as morphisms those of the charts of `X` that they give.

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberInclusion`: the functor from the small étale
  site of `Yᵢ` to the site of the charts of the `fᵢ`.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.isSheaf_of_forall_memberInclusion`: a presheaf on
  the site of the charts whose restriction to the small étale site of each `Yᵢ` is a sheaf is a
  sheaf.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `g : Y ⟶ X` be étale and `W` an étale chart of `Y`. Each morphism of charts of `X` to `W`
is an isomorphism followed by the image of a morphism of charts of `Y`. -/
theorem exists_iso_smallEtalePostcomp {X Y : AlgebraicSpaces B S hS} (g : Y ⟶ X)
    (hg : IsEtale B S hS g.hom) {W : SmallEtale B S hS Y.1} {Z : SmallEtale B S hS X.1}
    (q : Z ⟶ (smallEtalePostcomp B S hS g hg).obj W) :
    ∃ (V : SmallEtale B S hS Y.1) (e : Z ≅ (smallEtalePostcomp B S hS g hg).obj V) (h : V ⟶ W),
      q = e.hom ≫ (smallEtalePostcomp B S hS g hg).map h :=
  let F := SmallEtale.postcompOverInverse B S hS g hg W
  let e := (SmallEtale.postcompOverCounitIso B S hS g hg W).app (Over.mk q)
  ⟨(F.obj (Over.mk q)).left, ((Over.forget _).mapIso e).symm, (F.obj (Over.mk q)).hom,
    (Over.w e.inv).symm⟩

variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- A morphism of charts of `Yᵢ`, as a morphism of the site of the charts of the `fᵢ`. -/
def memberDiagHom {i : I} {W V : SmallEtale B S hS (Yi i).1} (g : W ⟶ V) :
    memberPair B S hS Yi f hf i W ⟶ memberPair B S hS Yi f hf i V :=
  InducedCategory.homMk ((smallEtalePostcomp B S hS (f i) (hf i)).map g)

/-- The functor from the small étale site of `Yᵢ` to the site of the charts of the `fᵢ`. -/
def memberInclusion (i : I) : SmallEtale B S hS (Yi i).1 ⥤ MemberSite B S hS Yi f hf where
  obj V := memberPair B S hS Yi f hf i V
  map h := memberDiagHom B S hS Yi f hf h
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Each morphism to an object of the image of `memberInclusion` is an isomorphism followed by the
image of a morphism. -/
theorem exists_iso_memberInclusion {i : I} {W : SmallEtale B S hS (Yi i).1}
    {A : MemberSite B S hS Yi f hf} (k : A ⟶ (memberInclusion B S hS Yi f hf i).obj W) :
    ∃ (V : SmallEtale B S hS (Yi i).1) (e : A ≅ (memberInclusion B S hS Yi f hf i).obj V)
      (h : V ⟶ W), k = e.hom ≫ (memberInclusion B S hS Yi f hf i).map h :=
  have ⟨V, e, h, he⟩ := exists_iso_smallEtalePostcomp B S hS (f i) (hf i) k.hom
  ⟨V, InducedCategory.isoMk e, h, InducedCategory.hom_ext he⟩

/-- The functor from the site of the charts of the `fᵢ` to the small étale site of `X` is locally
cover dense. -/
instance locallyCoverDense_memberFunctor :
    (memberFunctor B S hS Yi f hf).LocallyCoverDense (SmallEtale.topology B S hS X.1) where
  functorPushforward_functorPullback_mem A T := by
    convert T.2
    refine le_antisymm (Sieve.functorPullback_pushforward_le _ T.1) fun Z q hq ↦ ?_
    obtain ⟨V, e, h, rfl⟩ := exists_iso_smallEtalePostcomp B S hS (f A.1) (hf A.1) (W := A.2) q
    refine ⟨memberPair B S hS Yi f hf A.1 V, (memberInclusion B S hS Yi f hf A.1).map h, e.hom, ?_,
      rfl⟩
    have := T.1.downward_closed hq e.inv
    rwa [Iso.inv_hom_id_assoc] at this

/-- The preimage of a covering sieve under `memberInclusion` is a covering sieve. -/
theorem functorPullback_memberInclusion_mem {i : I} {W : SmallEtale B S hS (Yi i).1}
    {T : Sieve ((memberInclusion B S hS Yi f hf i).obj W)}
    (hT : T ∈ memberTopology B S hS Yi f hf _) :
    T.functorPullback (memberInclusion B S hS Yi f hf i) ∈
      SmallEtale.topology B S hS (Yi i).1 W := by
  have hT' : T.functorPushforward (memberFunctor B S hS Yi f hf) ∈
      SmallEtale.topology B S hS X.1 ((smallEtalePostcomp B S hS (f i) (hf i)).obj W) :=
    Functor.mem_restrictedTopology_iff.1 hT
  refine (SmallEtale.topology B S hS (Yi i).1).superset_covering ?_
    (SmallEtale.smallEtalePostcomp_cover_lift B S hS (f i) (hf i) W _ hT')
  rintro V h ⟨A, t, a, ht, hfac⟩
  have e : (memberInclusion B S hS Yi f hf i).map h =
      (InducedCategory.homMk a : (memberInclusion B S hS Yi f hf i).obj V ⟶ A) ≫ t :=
    InducedCategory.hom_ext hfac
  change T.arrows ((memberInclusion B S hS Yi f hf i).map h)
  exact e ▸ T.downward_closed ht _

/-- A presheaf of sets on the site of the charts of the `fᵢ` is a sheaf if its restriction to the
small étale site of each `Yᵢ` is. -/
theorem isSheaf_type_of_forall_memberInclusion (Q : (MemberSite B S hS Yi f hf)ᵒᵖ ⥤ Type w)
    (hQ : ∀ i, Presieve.IsSheaf (SmallEtale.topology B S hS (Yi i).1)
      ((memberInclusion B S hS Yi f hf i).op ⋙ Q)) :
    Presieve.IsSheaf (memberTopology B S hS Yi f hf) Q := by
  rintro ⟨i, W⟩ T hT x hx
  let G := memberInclusion B S hS Yi f hf i
  have hxs := hx.to_sieveCompatible
  obtain ⟨t, ht, htu⟩ := hQ i _ (functorPullback_memberInclusion_mem B S hS Yi f hf hT)
    (fun V h hh ↦ x (G.map h) hh) (fun _ _ _ a b _ _ hh₁ hh₂ e ↦ hx _ _ hh₁ hh₂ (by
      have h := congrArg G.map e
      rwa [Functor.map_comp, Functor.map_comp] at h))
  refine ⟨t, fun A k hk ↦ ?_, fun t' ht' ↦ htu t' fun V h hh ↦ ht' (G.map h) hh⟩
  obtain ⟨V, e, h, rfl⟩ := exists_iso_memberInclusion B S hS Yi f hf k
  have hj : T.arrows (G.map h) := by simpa using T.downward_closed hk e.inv
  exact (Q.map_comp_apply _ e.hom.op t).trans <|
    (congrArg (Q.map e.hom.op) (ht h hj)).trans (hxs (G.map h) e.hom hj).symm

/-- A presheaf of abelian groups on the site of the charts of the `fᵢ` is a sheaf if its restriction
to the small étale site of each `Yᵢ` is. -/
theorem isSheaf_of_forall_memberInclusion (Q : (MemberSite B S hS Yi f hf)ᵒᵖ ⥤ AddCommGrpCat.{w})
    (hQ : ∀ i, Presheaf.IsSheaf (SmallEtale.topology B S hS (Yi i).1)
      ((memberInclusion B S hS Yi f hf i).op ⋙ Q)) :
    Presheaf.IsSheaf (memberTopology B S hS Yi f hf) Q :=
  fun E ↦ isSheaf_type_of_forall_memberInclusion B S hS Yi f hf _ fun i ↦ hQ i E

/-- A presheaf of abelian groups on the site of the charts of the `fᵢ` is a sheaf if on the charts
of each `Yᵢ` it is a sheaf `Pᵢ` on the small étale site of `Yᵢ`. -/
theorem isSheaf_of_forall_memberDiagHom (Q : (MemberSite B S hS Yi f hf)ᵒᵖ ⥤ AddCommGrpCat.{w})
    (P : ∀ i, (SmallEtale B S hS (Yi i).1)ᵒᵖ ⥤ AddCommGrpCat.{w})
    (hP : ∀ i, Presheaf.IsSheaf (SmallEtale.topology B S hS (Yi i).1) (P i))
    (hobj : ∀ i V, Q.obj (op (memberPair B S hS Yi f hf i V)) = (P i).obj (op V))
    (hmap : ∀ i {V W : SmallEtale B S hS (Yi i).1} (a : W ⟶ V),
      HEq (Q.map (memberDiagHom B S hS Yi f hf a).op) ((P i).map a.op)) :
    Presheaf.IsSheaf (memberTopology B S hS Yi f hf) Q :=
  isSheaf_of_forall_memberInclusion B S hS Yi f hf Q fun i ↦
    (CategoryTheory.Functor.hext (fun V ↦ hobj i V.unop) fun _ _ a ↦ hmap i a.unop :
      (memberInclusion B S hS Yi f hf i).op ⋙ Q = P i) ▸ hP i

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
