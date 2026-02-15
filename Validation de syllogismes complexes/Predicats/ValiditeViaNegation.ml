open DiagVenn
open Formule_Syllogisme

(** est_valid_premiss_conc b1 b2 teste si pour deux combinaisons booléennes de
    formules pour syllogismes b1 et b2, b1 valide b2, en utilisant la méthode de
    la conjonction avec les diagrammes inverses de la conclusion *)
let est_valid_premiss_conc' (b1 : boolCombSyllogismes) (b2 : boolCombSyllogismes) : bool =
   let all_atomes =
      let prop_f1 = ValiditeNaive.extraire_formule b1 in
         let prop_f2 = ValiditeNaive.extraire_formule b2 in
           Proposition.Formule.union_atomes (Proposition.Formule.atomes prop_f1) (Proposition.Formule.atomes prop_f2) in
            let ds_premisses = DiagVenn.diags_of_bool_comb all_atomes b1 in
               let ds_neg_conclusion = DiagVenn.diags_of_bool_comb all_atomes (Non b2) in
                  let ds_conjunction = DiagVenn.conj_diag_list ds_premisses ds_neg_conclusion in
                     ds_conjunction = [];;

(** temoins_invalidite_premisses_conc' b1 b2 renvoie les diagrammes de la
    conjonction des diagrammes de b1 avec la négation de b2, qui contredisent
    chaque diagramme de b2 *)
let temoins_invalidite_premisses_conc' (b1 : boolCombSyllogismes)
    (b2 : boolCombSyllogismes) : diagramme list =
    let all_atomes =
       let prop_f1 = ValiditeNaive.extraire_formule b1 in
          let prop_f2 = ValiditeNaive.extraire_formule b2 in
             Proposition.Formule.union_atomes (Proposition.Formule.atomes prop_f1) (Proposition.Formule.atomes prop_f2) in
             let ds_premisses = DiagVenn.diags_of_bool_comb all_atomes b1 in
                let ds_neg_conclusion = DiagVenn.diags_of_bool_comb all_atomes (Non b2) in
                   DiagVenn.conj_diag_list ds_premisses ds_neg_conclusion;;
