open Hash;;
open Mathdata;;
open Inputdraft;;

let thypl = [
Logic.TpArr(Logic.TpArr(Logic.Base(0),Logic.Prop),Logic.Base(0));
Logic.TpArr(Logic.Base(0),Logic.TpArr(Logic.Base(0),Logic.Prop));
Logic.Base(0);
Logic.TpArr(Logic.Base(0),Logic.Base(0));
Logic.TpArr(Logic.Base(0),Logic.Base(0));
Logic.TpArr(Logic.Base(0),Logic.TpArr(Logic.TpArr(Logic.Base(0),Logic.Base(0)),Logic.Base(0)));
Logic.TpArr(Logic.Base(0),Logic.Base(0))];;
let thykl = [
hexstring_hashval "042dda2b34a2ebfa193a104324faf5219666788a71551ab9dd079136a7c6281d";
hexstring_hashval "770e356024df94789dc767ad29154fb817b6339b6526f6b4826cc678ae6937ab";
hexstring_hashval "05357566d69c1e942fba918ba630fe1befcd3b76747edaa23bf9e22c07e0bf80";
hexstring_hashval "efcc1652fa565b11ad9b7e6b61992946e170a56766124011245e25a95ef533d8";
hexstring_hashval "4f2357276dc7f58ae12c278fb7f133f1de0a4e899d0a1b4df22db544ef8fbfea";
hexstring_hashval "746e5a9564518580f673371a7891c1db2e38c91762155f302694c6b4cbf7c649";
hexstring_hashval "bf4c263ac4776c12ed6de40b226c687445f1e634eddf121ad52b2d095224ec74";
hexstring_hashval "4da93150e41630a98ea3fc30e9bc894dee0da4364b020ac8ee0a79d04508434f";
hexstring_hashval "04521121bc85ca3c89ee96767237629584fc96b34de1cf1a3f790ea4af4b0047";
hexstring_hashval "b3b6981b6de9a71189167e6208f1fa2be38ade4bd2a77084c6878323e6d97ab9";
hexstring_hashval "00ac81fe17c156a4ac6f8a4b0f730686a7acf0e26a713a5d0e7f9aab342ef273";
hexstring_hashval "c3f0de4cb966012957ca752938aa96a32c594389e7aea45227d571c0506618ba"];;
let thy = (thypl,thykl);;
let theory_id = "29c988c5e6c620410ef4e61bcfcbe4213c77013974af40759d8b732c07d61967";;
let th = Some (hexstring_hashval theory_id);;

let object_id root a = hashtag (hashopair2 th (hashpair root (hashtp a))) 32l
let known_id root = hashtag (hashopair2 th root) 33l

let mysql_utf8_literal s =
  let digits = "0123456789ABCDEF" in
  let b = Buffer.create (2 * String.length s + 32) in
  Buffer.add_string b "CONVERT(X'";
  String.iter (fun c ->
    let byte = Char.code c in
    Buffer.add_char b digits.[byte lsr 4];
    Buffer.add_char b digits.[byte land 15]) s;
  Buffer.add_string b "' USING utf8mb4)";
  Buffer.contents b

let mysql = "/usr/bin/mysql"

(* Read credentials from the client's option files. A dropped connection
   must fail the batch since it also loses the transaction. *)
let mysql_args =
  let options = match Sys.getenv_opt "PAS_MYSQL_DEFAULTS_FILE" with
    | Some path -> ["--defaults-file=" ^ path]
    | None -> []
  in
  Array.of_list (mysql :: options @
    ["--user=pfa_bot"; "--database=pfa"; "--batch"; "--skip-force"; "--skip-reconnect"])

let check_mysql_status operation subject = function
  | Unix.WEXITED 0 -> ()
  | Unix.WEXITED code ->
      failwith (Printf.sprintf "MySQL %s failed for %S (exit %d)" operation subject code)
  | Unix.WSIGNALED signal | Unix.WSTOPPED signal ->
      failwith (Printf.sprintf "MySQL %s interrupted for %S (signal %d)" operation subject signal)

let run_mysql_batch source sql_path =
  let input = Unix.openfile sql_path [Unix.O_RDONLY; Unix.O_CLOEXEC] 0 in
  let pid = Fun.protect ~finally:(fun () -> Unix.close input) (fun () ->
    Unix.create_process mysql mysql_args input Unix.stdout Unix.stderr) in
  let rec wait () =
    try snd (Unix.waitpid [] pid)
    with Unix.Unix_error (Unix.EINTR, _, _) -> wait ()
  in
  check_mysql_status "import" source (wait ())

let open_mysql_lookup () =
  let args = Array.append mysql_args [|"--skip-column-names"; "--unbuffered"|] in
  Unix.open_process_args mysql args

let mysql_known_exists (replies, requests) known_id =
  let response =
    try
      (* Echo the requested ID so each response is tied to its query. *)
      Printf.fprintf requests
        "SELECT '%s', EXISTS (SELECT 1 FROM `known` WHERE `knownid` = '%s');\n%!"
        known_id known_id;
      input_line replies
    with
    | End_of_file ->
        failwith (Printf.sprintf "MySQL lookup connection closed while checking theorem %s" known_id)
    | Sys_error message ->
        failwith (Printf.sprintf "MySQL lookup failed for theorem %s: %s" known_id message)
  in
  match String.split_on_char '\t' response with
  | [id; "1"] when id = known_id -> true
  | [id; "0"] when id = known_id -> false
  | _ -> failwith (Printf.sprintf "Unexpected MySQL response for theorem %s" known_id)

let import_pfg_file source doc_id contents knowns =
  let path, sql = Filename.open_temp_file "checkdocs-" ".sql" in
  Fun.protect ~finally:(fun () -> close_out_noerr sql; Sys.remove path) (fun () ->
    output_string sql "START TRANSACTION;\n";
    Printf.fprintf sql
      "INSERT INTO `pfadoc` (`pfadocid`, `name`, `contents`) VALUES ('%s', %s, %s) ON DUPLICATE KEY UPDATE `pfadocid` = `pfadocid`;\n"
      doc_id (mysql_utf8_literal source) (mysql_utf8_literal contents);
    (* Keep the original document associated with a theorem on re-import. *)
    List.iter (fun (known_id, tmroot) ->
      Printf.fprintf sql
        "INSERT INTO `known` (`knownid`, `tmroot`, `initpfadoc`) VALUES ('%s', '%s', '%s') ON DUPLICATE KEY UPDATE `knownid` = `knownid`;\n"
        (hashval_hexstring known_id) (hashval_hexstring tmroot) doc_id) knowns;
    output_string sql "COMMIT;\n";
    close_out sql;
    run_mysql_batch source path)

let checkdocs2_main oc hr =
  let locgvtph : (hashval,unit) Hashtbl.t = Hashtbl.create 100 in
  let locgvknh : (hashval,unit) Hashtbl.t = Hashtbl.create 100 in
  let locgvtp _ h1 a =
    Hashtbl.mem locgvtph (object_id h1 a)
  in
  let locgvkn =
    (fun _ k -> Hashtbl.mem locgvknh k)
  in
  let cnt = ref 0 in
  let tm = Unix.gettimeofday() in
  let prevtm = ref tm in
  let prevcnt = ref !cnt in
  let checkdocs2 h f =
    begin
      try
        while true do
          let d : Logic.doc = Marshal.from_channel f in
          incr cnt;
          match Checking.check_doc (ref 0) locgvtp locgvkn th thy d with
          | None -> raise (Failure (Printf.sprintf "Doc %d failed\n" !cnt))
          | Some(gsl,kl) ->
             (** now, export types of hashes of (potentially) new defns and export hashes of (potentially) new knowns **)
             List.iter (fun ((h,a),_) -> Hashtbl.replace locgvtph (object_id h a) ()) gsl;
             List.iter (fun (k,_) -> Hashtbl.replace locgvknh (known_id k) ()) kl
        done
      with End_of_file ->
        close_in f;
        let nowtm = Unix.gettimeofday() in
        Printf.fprintf oc "Done with %s\nDocs: %d (%d)\nTime: %f (%f)\n%!" h (!cnt - !prevcnt) !cnt (nowtm -. !prevtm)  (nowtm -. tm);
        prevcnt := !cnt;
        prevtm := nowtm;
    end
  in
  List.iter (fun h -> let f = open_in_bin h in checkdocs2 h f) hr;;

let checkpfgdocs_main oc mar hr =
  let timing = Sys.getenv_opt "PAS_TIMING" = Some "1" in
  let measure elapsed work =
    if timing then begin
      let started = Unix.gettimeofday () in
      let result = work () in
      elapsed := !elapsed +. (Unix.gettimeofday () -. started);
      result
    end else
      work ()
  in
  let lookup_count = ref 0 in
  let lookup_time = ref 0.0 in
  let mysql_lookup = lazy (open_mysql_lookup ()) in
  let locgvtph : (hashval,unit) Hashtbl.t = Hashtbl.create 100 in
  let locgvknh : (hashval,unit) Hashtbl.t = Hashtbl.create 100 in
  let locgvtp _ h1 a =
    Hashtbl.mem locgvtph (object_id h1 a)
  in
  let locgvkn _ k =
    if Hashtbl.mem locgvknh k then true
    else begin
      let known_id = hashval_hexstring k in
      if timing then incr lookup_count;
      let exists = measure lookup_time (fun () ->
        mysql_known_exists (Lazy.force mysql_lookup) known_id) in
      if exists then begin
        Hashtbl.replace locgvknh k ();
        true
      end else begin
        Printf.eprintf "Unknown proposition %s\n%!" known_id;
        false
      end
    end
  in
  let cnt = ref 0 in
  let tm = Unix.gettimeofday() in
  let prevtm = ref tm in
  let prevcnt = ref !cnt in
  let check_file h =
    let started = if timing then Unix.gettimeofday () else 0.0 in
    let check_time = ref 0.0 in
    let import_time = ref 0.0 in
    lookup_count := 0;
    lookup_time := 0.0;
    let knowns = ref [] in
    let docs = ref [] in
    let rec check_next f =
      match (try Some (input_token f) with End_of_file -> None) with
      | None -> ()
      | Some "Document" ->
          let d =
            try
              if input_token f <> theory_id then
                failwith "Only hotg documents are supported";
              let (d, _, _, _, _, _, _, _, _, _, _, _, _) = input_doc_2 f th in
              d
            with End_of_file ->
              failwith (Printf.sprintf "Unexpected end of document in %S" h)
          in
          incr cnt;
          (match measure check_time (fun () ->
             Checking.check_doc (ref 0) locgvtp locgvkn th thy d) with
           | None -> failwith (Printf.sprintf "Doc %d failed in %S" !cnt h)
           | Some (gsl, kl) ->
               List.iter (fun ((root, a), _) ->
                 Hashtbl.replace locgvtph (object_id root a) ()) gsl;
               List.iter (fun (root, _) ->
                 let id = known_id root in
                 if not (Hashtbl.mem locgvknh id) then
                   knowns := (id, root) :: !knowns;
                 Hashtbl.replace locgvknh id ()) kl);
          if mar then docs := d :: !docs;
          check_next f
      | Some _ -> failwith "Document does not begin with Document"
    in
    let contents = In_channel.with_open_bin h In_channel.input_all in
    if not (String.is_valid_utf_8 contents) then
      failwith (Printf.sprintf "Invalid UTF-8 in %S" h);
    (* Check the same bytes that will be hashed and imported. *)
    let path, snapshot = Filename.open_temp_file ~mode:[Open_binary] "pas-" ".pfg" in
    Fun.protect ~finally:(fun () -> close_out_noerr snapshot; Sys.remove path) (fun () ->
      output_string snapshot contents;
      close_out snapshot;
      In_channel.with_open_bin path check_next);
    if !cnt > !prevcnt then begin
      let doc_id = hashval_hexstring (Sha256.sha256str contents) in
      measure import_time (fun () ->
        import_pfg_file h doc_id contents (List.rev !knowns))
    end;
    if mar then begin
      let moc = open_out_bin (h ^ ".bin") in
      Fun.protect ~finally:(fun () -> close_out_noerr moc) (fun () ->
        List.iter (fun d -> Marshal.to_channel moc d []) (List.rev !docs);
        close_out moc)
    end;
    let nowtm = Unix.gettimeofday() in
    Printf.fprintf oc "Done with %s\nDocs: %d (%d)\nTime: (%f) %f\n%!"
      h (!cnt - !prevcnt) !cnt (nowtm -. !prevtm) (nowtm -. tm);
    if timing then begin
      let proof_time = !check_time -. !lookup_time in
      let other_time = nowtm -. started -. !check_time -. !import_time in
      Printf.eprintf
        "Timing for %S\nProof checking: %.3fs\nMySQL lookups: %.3fs (%d queries)\nSQL import: %.3fs\nOther work: %.3fs\n%!"
        h proof_time !lookup_time !lookup_count !import_time other_time
    end;
    prevtm := nowtm;
    prevcnt := !cnt
  in
  let close_lookup () =
    if Lazy.is_val mysql_lookup then begin
      let (_, requests) as channels = Lazy.force mysql_lookup in
      close_out_noerr requests;
      check_mysql_status "lookup session" "pfa" (Unix.close_process channels)
    end
  in
  (* A closed mysql pipe should surface as an I/O error. *)
  let previous_sigpipe = Sys.signal Sys.sigpipe Sys.Signal_ignore in
  Fun.protect ~finally:(fun () -> Sys.set_signal Sys.sigpipe previous_sigpipe) (fun () ->
    match List.iter check_file hr with
    | () -> close_lookup ()
    | exception exn ->
        let backtrace = Printexc.get_raw_backtrace () in
        (try close_lookup () with _ -> ());
        Printexc.raise_with_backtrace exn backtrace);;

let format_statement names statement =
  let open Logic in
  let buffer = Buffer.create 128 in
  let add = Buffer.add_string buffer in
  let grouped needed render =
    if needed then add "(";
    render ();
    if needed then add ")"
  in
  let rec typ nested = function
    | Base 0 -> add "set"
    | Base i -> add ("base" ^ string_of_int i)
    | Prop -> add "Prop"
    | TpArr (a, b) ->
        grouped nested (fun () -> typ true a; add " → "; typ false b)
  in
  let rec term variables precedence = function
    | DB (_, index) ->
        add (List.nth variables index)
    | TmH (_, root) ->
        add (match Hashtbl.find_opt names root with
             | Some name -> name
             | None -> "#" ^ hashval_hexstring root)
    | Prim (_, 2) -> add "∅"
    | Prim (_, index) -> add ("Prim" ^ string_of_int index)
    | Ap (_, Ap (_, Prim (_, 1), left), right) ->
        infix variables precedence 2 " ∈ " left right
    | Ap (_, fn, arg) ->
        grouped (precedence > 3) (fun () ->
          term variables 3 fn; add " "; term variables 4 arg)
    | Lam (_, a, body) -> binder variables precedence "λ" a body
    | All (_, a, body) -> binder variables precedence "∀" a body
    | Ex (_, a, body) -> binder variables precedence "∃" a body
    | Imp (_, left, right) ->
        grouped (precedence > 1) (fun () ->
          term variables 2 left; add " → "; term variables 1 right)
    | Eq (_, _, left, right) ->
        infix variables precedence 2 " = " left right
  and infix variables precedence level operator left right =
    grouped (precedence > level) (fun () ->
      term variables (level + 1) left; add operator; term variables (level + 1) right)
  and binder variables precedence symbol a body =
    let variable = "x" ^ string_of_int (List.length variables) in
    grouped (precedence > 0) (fun () ->
      add symbol; add variable; add " : "; typ false a; add ". ";
      term (variable :: variables) 0 body)
  in
  term [] 0 statement;
  Buffer.contents buffer

let print_theorem root file =
  let root = hexstring_hashval root in
  let first_known = ref None in
  let exception Found of (proposition_source * string) in
  let on_proposition names proposition =
    if proposition.root = root then
      match proposition.proof_range with
      | Some _ -> raise (Found (proposition, format_statement names proposition.statement))
      | None when !first_known = None ->
          first_known := Some (proposition, format_statement names proposition.statement)
      | None -> ()
  in
  let result =
    try
      In_channel.with_open_bin file (fun input ->
        let rec scan () =
          match (try Some (input_token input) with End_of_file -> None) with
          | None -> !first_known
          | Some "Document" ->
              if input_token input <> theory_id then failwith "Only HOTG documents are supported";
              ignore (input_doc_2 ~on_proposition input th);
              scan ()
          | Some _ -> failwith "Document does not begin with Document"
        in
        scan ())
    with Found result -> Some result
  in
  match result with
  | None -> exit 1
  | Some (proposition, statement) ->
      let start, length = Option.value ~default:(0, 0) proposition.proof_range in
      Printf.printf "%d %d %d\n%s\n%s\n" proposition.offset start length proposition.name statement

let () =
  let usage oc =
    Printf.fprintf oc "Usage: pas [-pfg | -pfgdebug | -marshal] FILE...\n       pas -theorem TERM_ROOT FILE.pfg\n"
  in
  match Array.to_list Sys.argv with
  | [_; ("-h" | "--help")] -> usage stdout
  | _ :: "-pfg" :: (_ :: _ as files) -> checkpfgdocs_main stdout false files
  | _ :: "-pfgdebug" :: (_ :: _ as files) ->
      debug := true;
      checkpfgdocs_main stdout false files
  | _ :: "-marshal" :: (_ :: _ as files) -> checkpfgdocs_main stdout true files
  | [_; "-theorem"; root; file] -> print_theorem root file
  | _ :: file :: files when not (String.starts_with ~prefix:"-" file) ->
      checkdocs2_main stdout (file :: files)
  | _ -> usage stderr; exit 2
