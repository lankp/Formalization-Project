/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberSiteOfPresheaf/
CompositionLaw.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteOfPresheaf.TransitionNaturality

/-!
# Composition of the restriction maps of a descent datum

Let `D` be a descent datum of quasi-coherent modules `Fᵢ` for étale morphisms `fᵢ : Yᵢ ⟶ X`. The
site of the charts of the `fᵢ` has as objects the pairs of an index `i` and an étale chart `V` of
`Yᵢ`.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberTransitionEtaleForm_comp`: for two composable
  morphisms of charts of `X`, the restriction maps of a descent datum compose.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

section CoverDense

/-- For morphisms of charts of `X` from `V''` to `V'` and from `V'` to `V`, the transition
isomorphisms of a descent datum on sections compose to that for the composition. -/
theorem memberTransitionEtaleForm_comp (D : DescentDatum B S hS Yi f) {i j k : I}
    (V : SmallEtale B S hS (Yi i).1) (V' : SmallEtale B S hS (Yi j).1)
    (V'' : SmallEtale B S hS (Yi k).1)
    (a : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V)
    (b : (smallEtalePostcomp B S hS (f k) (hf k)).obj V'' ⟶
      (smallEtalePostcomp B S hS (f j) (hf j)).obj V')
    (idq : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f j) (hf j)).obj V') (hidq : idq = (𝟙 ((smallEtalePostcomp B S hS
        (f j) (hf j)).obj V')))
    (idr : (smallEtalePostcomp B S hS (f k) (hf k)).obj V'' ⟶
      (smallEtalePostcomp B S hS (f k) (hf k)).obj V'') (hidr : idr = (𝟙 ((smallEtalePostcomp B S hS
        (f k) (hf k)).obj V'')))
    (ba : (smallEtalePostcomp B S hS (f k) (hf k)).obj V'' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V) (hba : ba = b ≫ a)
    (cc : (smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf V V'' ba)
      (isEtale_memberChartMap B S hS Yi f hf V V'' ba)).obj (chartSpaceIdChart B S hS (Yi k) V'') ⟶
      (smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf V V' a) (isEtale_memberChartMap B S
        hS Yi f hf V V' a)).obj (chartSpaceIdChart B S hS (Yi j) V'))
    (hcc : HEq cc ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf V V' a)
      (isEtale_memberChartMap B S hS Yi f hf V V' a)).map (memberChartSpaceHom B S hS Yi f hf V' V''
      b)))
    (e : (smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf V' V'' b) (isEtale_memberChartMap
      B S hS Yi f hf V' V'' b)).obj (chartSpaceIdChart B S hS (Yi k) V'') ⟶
      (smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf V' V' idq) (isEtale_memberChartMap B
        S hS Yi f hf V' V' idq)).obj (chartSpaceIdChart B S hS (Yi j) V'))
    (he : HEq e ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf V' V' idq)
      (isEtale_memberChartMap B S hS Yi f hf V' V' idq)).map (memberChartSpaceHom B S hS Yi f hf V'
      V'' b)))
    (W : SmallEtale B S hS (Yi i).1)
    (eg : ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf V V' a)
      (isEtale_memberChartMap B S hS Yi f hf V V' a)).obj
      (chartSpaceIdChart B S hS (Yi j) V')) ⟶ W)
    (eba : ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf V V'' ba)
      (isEtale_memberChartMap B S hS Yi f hf V V'' ba)).obj
      (chartSpaceIdChart B S hS (Yi k) V'')) ⟶ W)
    (m : (D.F i).val.obj (Opposite.op W))
    (ht : (ModuleCat.Hom.hom ((D.F i).val.map eba.op) m) = (D.F i).val.map cc.op (ModuleCat.Hom.hom
      ((D.F i).val.map eg.op) m)) :
    (transitionEtaleForm B S hS Yi f D j k (memberChartPair B S hS Yi f hf V' V'' b)
          (memberChartMap B S hS Yi f hf V' V'' b)
          (memberChartMap B S hS Yi f hf V'' V'' idr)
          (isEtale_memberChartMap B S hS Yi f hf V' V'' b)
          (isEtale_memberChartMap B S hS Yi f hf V'' V'' idr)
          (memberChartPair_fst B S hS Yi f hf V' V'' b)
          (memberChartPair_snd_of_eq_id B S hS Yi f hf V' V'' b idr hidr)).val.app (Opposite.op
            (chartSpaceIdChart B S hS (Yi k) V''))
        (ModuleCat.Hom.hom ((D.F j).val.map e.op)
          ((transitionEtaleForm B S hS Yi f D i j (memberChartPair B S hS Yi f hf V V' a)
          (memberChartMap B S hS Yi f hf V V' a)
          (memberChartMap B S hS Yi f hf V' V' idq)
          (isEtale_memberChartMap B S hS Yi f hf V V' a)
          (isEtale_memberChartMap B S hS Yi f hf V' V' idq)
          (memberChartPair_fst B S hS Yi f hf V V' a)
          (memberChartPair_snd_of_eq_id B S hS Yi f hf V V' a idq hidq)).val.app (Opposite.op
            (chartSpaceIdChart B S hS (Yi j) V')) (ModuleCat.Hom.hom ((D.F i).val.map eg.op) m))) =
      (transitionEtaleForm B S hS Yi f D i k (memberChartPair B S hS Yi f hf V V'' ba)
          (memberChartMap B S hS Yi f hf V V'' ba)
          (memberChartMap B S hS Yi f hf V'' V'' idr)
          (isEtale_memberChartMap B S hS Yi f hf V V'' ba)
          (isEtale_memberChartMap B S hS Yi f hf V'' V'' idr)
          (memberChartPair_fst B S hS Yi f hf V V'' ba)
          (memberChartPair_snd_of_eq_id B S hS Yi f hf V V'' ba idr hidr)).val.app (Opposite.op
            (chartSpaceIdChart B S hS (Yi k) V''))
          (ModuleCat.Hom.hom ((D.F i).val.map eba.op) m) := by
  refine transitionEtaleForm_base_comp B S hS Yi f (T := chartSpace B S hS (Yi j) V')
    (T' := chartSpace B S hS (Yi k) V'') D (chartMap B S hS X b) (isEtale_chartMap B S hS X b) i j k
    _ _ _ (isEtale_memberChartMap B S hS Yi f hf V V' a)
    (isEtale_memberChartMap B S hS Yi f hf V' V' idq) _ _ _
    (isEtale_memberChartMap B S hS Yi f hf V V'' ba) (isEtale_memberChartMap B S hS Yi f hf V' V''
    b)
    (isEtale_memberChartMap B S hS Yi f hf V'' V'' idr) ?_ ?_
    (memberChartPair_fst B S hS Yi f hf V V' a)
    (memberChartPair_snd_of_eq_id B S hS Yi f hf V V' a idq hidq) ?_ ?_ _ _
    (memberChartPair_fst B S hS Yi f hf V' V'' b)
    (memberChartPair_snd_of_eq_id B S hS Yi f hf V' V'' b idr hidr)
    (memberChartPair_fst B S hS Yi f hf V V'' ba)
    (memberChartPair_snd_of_eq_id B S hS Yi f hf V V'' ba idr hidr)
    (chartSpaceIdChart B S hS (Yi k) V'') (chartSpaceIdChart B S hS (Yi j) V')
    (memberChartSpaceHom B S hS Yi f hf V' V'' b) (ModuleCat.Hom.hom ((D.F i).val.map eg.op) m)
    (ModuleCat.Hom.hom ((D.F i).val.map eba.op) m) cc hcc ht e he
  all_goals subst hba hidq
  · rfl
  · rfl
  · exact (Category.assoc _ _ _).trans (congrArg _ (memberChartPair_fst B S hS Yi f hf V V' a))
  · exact (Category.assoc _ _ _).trans
      (congrArg _ (memberChartPair_snd_of_eq_id B S hS Yi f hf V V' a _ rfl))

/-- The morphism of charts of `Yᵢ` given by a composition of morphisms of charts of `X`, as the
image of the morphism for the first factor. -/
theorem heq_memberChartSpaceHom_postcomp
    (p q r : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q) (h : q ⟶ r) : HEq
    (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS
      Yi f hf g.unop))
        (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf
          g.unop))).map (memberChartSpaceHom B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi f
          hf h.unop))) :
      (smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 r.unop.2 (memberHom B S hS
        Yi f hf (g ≫ h).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 r.unop.2 (memberHom B
        S hS Yi f hf (g ≫ h).unop))).obj (chartSpaceIdChart B S hS (Yi r.unop.1) r.unop.2) ⟶
      (smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS
        Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS
        Yi f hf g.unop))).obj (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))
    ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS
      Yi f hf g.unop))
        (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf
          g.unop))).map (memberChartSpaceHom B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi f
          hf h.unop))) := HEq.rfl

/-- The morphism of charts given by a morphism of charts of `X`, as the image of
`memberChartSpaceHom`. -/
theorem heq_memberTransitionHom_postcomp
    (q r : (MemberSite B S hS Yi f hf)ᵒᵖ) (h : q ⟶ r) : HEq
    ((memberTransitionHom B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi f hf h.unop)) :
      ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS
      Yi f hf h.unop)) (isEtale_memberChartMap B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi
      f hf h.unop))).obj (chartSpaceIdChart B S hS (Yi r.unop.1) r.unop.2)) ⟶ ((smallEtalePostcomp B
      S hS (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS Yi f hf (𝟙 q).unop))
      (isEtale_memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS Yi f hf (𝟙
      q).unop))).obj (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2)))
    ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS
      Yi f hf (𝟙 q).unop)) (isEtale_memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S
      hS Yi f hf (𝟙 q).unop))).map (memberChartSpaceHom B S hS Yi f hf q.unop.2 r.unop.2 (memberHom
      B S hS Yi f hf h.unop))) := HEq.rfl

end CoverDense

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
