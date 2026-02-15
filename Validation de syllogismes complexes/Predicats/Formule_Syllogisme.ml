open Proposition.Formule

(** Type des formules utilisées pour les syllogismes *)
type formule_syllogisme = PourTout of formule | IlExiste of formule

(** string_of_formule_log_prop_var s f : conversion d'une formule f en chaîne de
    caractères, en les représentant comme des prédicats unaires appliqués sur
    des occurrences de la variable s. *)
let rec string_of_formule_log_prop_var (s : string) (f : formule) : string = match f with 
  | Bot -> "⊥"
  | Top -> "⊤"
  | Atome p -> p ^ "(" ^ s ^ ")"
  | Imp (f1, f2) -> 
    "(" ^ (string_of_formule_log_prop_var s f1) ^ " → " ^ (string_of_formule_log_prop_var s f2) ^ ")"
  | Ou (f1, f2) -> 
    "(" ^ (string_of_formule_log_prop_var s f1) ^ " ∨ " ^ (string_of_formule_log_prop_var s f2) ^ ")"
  | Et (f1, f2) -> 
    "(" ^ (string_of_formule_log_prop_var s f1) ^ " ∧ " ^ (string_of_formule_log_prop_var s f2) ^ ")"
  | Non f' -> 
    "¬" ^ (string_of_formule_log_prop_var s f');;

(** string_of_formule_syllogisme f : conversion d'une formule f en chaîne de
    caractères, en considérant des prédicats unaires appliqués sur des
    occurrences de la variable s. *)
let string_of_formule_syllogisme (fs : formule_syllogisme) : string =
   let var_name = "x" in 
      match fs with
   | PourTout f -> let corps = string_of_formule_log_prop_var var_name f in
    "∀" ^ var_name ^ " (" ^ corps ^ ")"
   | IlExiste f -> let corps = string_of_formule_log_prop_var var_name f in
    "∃" ^ var_name ^ " (" ^ corps ^ ")";;

(** Type des combinaisons booléennes pour les syllogismes *)
type boolCombSyllogismes =
  | Vrai
  | Faux
  | Base of formule_syllogisme
  | Et of boolCombSyllogismes * boolCombSyllogismes
  | Ou of boolCombSyllogismes * boolCombSyllogismes
  | Non of boolCombSyllogismes
