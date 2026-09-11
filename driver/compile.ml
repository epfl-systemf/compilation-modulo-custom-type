let print_program (filename, name_table, prog) =
  List.iter
    (fun (id, name) -> Hashtbl.replace Camlcoq.string_of_atom id name)
    name_table;
  let oc = open_out filename in
  let fmt = Format.formatter_of_out_channel oc in
  PrintClight.print_program PrintClight.Clight2 fmt prog;
  Format.pp_print_flush fmt ();
  close_out oc;
  print_endline ("wrote " ^ filename)

let progs =
  [ ("sort.c", SortCompile.Default.name_table, SortCompile.Default.cprog)
  ; ("sort-char.c", SortCompile.Char.name_table, SortCompile.Char.cprog)
  ; ("sort-char-array.c", SortCompile.CharArray.name_table, SortCompile.CharArray.cprog)
  ; ("pool.c", PoolDemo.Pool.name_table, PoolDemo.Pool.cprog)
  ;
  ]

let () =
  List.iter print_program progs
