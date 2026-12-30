module

public import PeakReview.Proofs.MixZ22.Part0011

/-! Mixed root zero, proposed leaf ranks 20430400 through 20452719. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrrrrrllllrl : start.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6aeb43743934d95b36299b34d8d935a86ae712b5a69a9ad073868d63cb4d9b1a36879c731b361b36341e6698ead635606ea3741ba8dd431b35a6c731a6cd639ac398d0f3b0e70d9b0d9b1ce0d9b1b361b3639c1b361ad358d80ecd8cd36b46d6866879c6ce1b361b36361b3639c366c6c366c366c6c035d5a86ead940d5d5a86ead4186d8ec2ce9d160dd1c65caad9a6b4356cd6839c3471d98f4e0b71b0f38cea746361e59b361b638d9c366c1b38d366c60767331b0eb3671b360d9c6c06eb48dda40dd166eb48dd430e715d3a2c0
  decide +kernel

theorem part_llrlrlrrrrrllllrr : start.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1e761c8f0f71b0e5c8d8f2e475a1ce34d83b266c76c06cd8dc356cc76460fe60fca09eb4f26c35b01f2cecd8359b1b6b46d680779c6ce06db3639c366c6d801f2d0ee9c74e80df3638d9c00f87d6c6e01a769d0ec36363c66c35a7339c34e9c738686b4f319b9c3400f3370e706dac1fce07e504f69ccf261ae600
  decide +kernel

theorem part_llrlrlrrrrrllllr : start.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r (by decide +kernel) part_llrlrlrrrrrllllrl part_llrlrlrrrrrllllrr

theorem part_llrlrlrrrrrllll : start.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l (by decide +kernel) part_llrlrlrrrrrlllll part_llrlrlrrrrrllllr

theorem part_llrlrlrrrrrlllr : start.l.l.r.l.r.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x78fa82d9659d68cd5d38a1acea0eeb0761f0f074b93ca0
  decide +kernel

theorem part_llrlrlrrrrrlll : start.l.l.r.l.r.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.l.l (by decide +kernel) part_llrlrlrrrrrllll part_llrlrlrrrrrlllr

theorem part_llrlrlrrrrrllrl : start.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ba39a3b3869d5b9331ad60e710e9cec876c70e683d256ae9d149ad9b1d43e948e4ea43b8e371361e71ce1ce27370f01b38dc7472738f0e870d99c6cdc369b660d9b86b60e71b4da873639b80e71c9b39c01e8cf38e36707a5ce80d5b38d9c371d1c9b8db0f1c0dd4073b8f0f0d839e71ce1e707370f00f1f88797233b8dc366c1e96e006ce8e36c70d728e9366b691ad86cd98d86d3a3a636c6d1b4e81ad60f4a56d334e5c9ad1d30d5ccc3a435ad3a89ea50dc71b26ce34d9c1ad93a1ce36364e71b686e368738dd03669a6ce63606d3a3936c6b46d835ca3a4d9b872d91ad3686e36c366c369ad06d38e4dc6d1b4e06b663a078b5738cd9874357333663ca303ae5265cb9a784ed23d240
  decide +kernel

theorem part_llrlrlrrrrrllrr : start.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b8dc335ab5a35a741d26c9b4d5ad3a0d9c39c839c78fc60761e535e2365b38cda6d18395b38d36706b586ce674f03b360f3a1dc0d99ad38d035a6acf4678c43cc9e3398d66e306ec36359c6cc6cd9368e69b40733c65ad035adca1cb9a7384764f21e8f38cd9835ad72836b46d900
  decide +kernel

theorem part_llrlrlrrrrrllr : start.l.l.r.l.r.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.l.r (by decide +kernel) part_llrlrlrrrrrllrl part_llrlrlrrrrrllrr

theorem part_llrlrlrrrrrll : start.l.l.r.l.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.l (by decide +kernel) part_llrlrlrrrrrlll part_llrlrlrrrrrllr

theorem part_llrlrlrrrrrlrlll : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x738aeb9c4a7954533ad1d9c73866b8dc39c341d3b38e6738341b8dc1a6e3639c34d68d9b2d4d6a39c3366b1b35873860d9a6c66b46cd6a6d1ce19b58dad0e70c0dad686d740e711d3a2b50d5a7538a5d3cb930dd0f470d356c5ad1d9d1ce19b5a36b439c30768f2e4cdad1c72606f43707388e715a83ad475a84
  decide +kernel

theorem part_llrlrlrrrrrlrllrll : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cacead435756a0e70d366c56cd8c9c6b4ce71ce1ad0d97388d5a8738ad9b14cd59ccd8d86b9c46ad41ce1ce235a3b3639c399359b1ce1cc879c7386cd86cd8c763b0ec760d9b0d9b1cc0766c731a6cd8e70d0f2d358e787386cd835a66cd8d806b4d72373a3606ead94375b2431ad34d98d969b2d1ce1a9b398d9cc39c350ed3b0d9d8366c359b1ce0d99b386ce36706b4d61b2d93568d80d9b1ab4d68e70d366cc6cd61ce1a1e761cec1b361b3639c1b38d9c3671b360d66b0d69ad1b00d6a733661ae99d30355d95a86abab5061b636c2cec76160
  decide +kernel

theorem part_llrlrlrrrrrlrllrlrl : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d71b87387389b2d8d968e70e710ecd8d9b0d9b1b360d9b1b341d9b1b36618766c6cd86cd8d9b06cd8d9b03b36366b4303b3639c39c4d69ad1ce1ce21ec7876386cd86cd8c6d3b0e9d8366c366c60356a6ad46b4d5a8374ba46ead4136731b1ad31b2d9365b239c39c4d9b1b361ce1ce21b99cc7336706cd8d9b036cd8d9ac30d699b36366c369b606b4cda6d8606b4d8d66365b26cb647387389b36366c39c39c43669b38d9b0d9b1b360d9b0d69ad18d9cc6ce61b3686b64d6c8c06ad4d5aa35aa6ad506acd99b2cc3566ad5a8235ac6d859b63b0b0
  decide +kernel

theorem part_llrlrlrrrrrlrllrlrr : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6ccae36738ae71436566ce55ca8370d366c56cd8cd1b4733636364e71ce1b1b36239c5738a1b362b66c663635a6c6c9ce39c3636711ce2b9c507a387388d68
  decide +kernel

theorem part_llrlrlrrrrrlrllrlr : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.l.r (by decide +kernel) part_llrlrlrrrrrlrllrlrl part_llrlrlrrrrrlrllrlrr

theorem part_llrlrlrrrrrlrllrl : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_llrlrlrrrrrlrllrll part_llrlrlrrrrrlrllrlr

theorem part_llrlrlrrrrrlrllrrll : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7d4ece0e71cc6ad9b01e79c6c3ce39c01ea79c74e80ef38dc00f87dc6e019b2b5a9b2e70d366d1b1ce1a1ad3c99cb9c34035b3b1e1d8e1b38d8d5a6b41ad8d6c35c9ae1b358d9ac03acdd3b0e9d80d9a6cd9b1b361b36366c00d9ce398d66b4d835c6b1ce36b46d68077a761ce06b6cd8d9b0d9b1b36001b3666e7074e3720edba3740d9b335a6cd86b4d9b003dc6879e41ced6c6e1ad8d6c00ead1d87275a6cd1ad3583ce0e61d96c8eb43ad1c1d4e3ad35a1e60d730ea9d474e06ad36731b39874e8729d3a3b1d8343569ae6363a70d3a74763a1a00
  decide +kernel

theorem part_llrlrlrrrrrlrllrrlr : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7a9d1ad1b3cc66e370d074f936039c6c6b64e8c3dc471738cdc6e0d99ce0d9b1ce1b37073b0e7606e370d9c0e598e6727638e9c1d3a3a70dc6c1ba3743a718e9d1c0d9c6c6e363746e81b38e67381ac6ba71c8e9c726cd0dd1b869d3a301e70cd8f3a37079c1b38396c770356a9ccce6686b536731d07380
  decide +kernel

theorem part_llrlrlrrrrrlrllrrl : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.l (by decide +kernel) part_llrlrlrrrrrlrllrrll part_llrlrlrrrrrlrllrrlr

theorem part_llrlrlrrrrrlrllrrrlll : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6ba5d23a5c9cb43a761d3b06b635b0ec9d074e8e9d1d8e03678e398e71c738e1ab68d5b40d71ac6b98d9c366b1acd9803729cad474e39c3671d3a0e9d1d2e701e669ccd35746ba072cd8e671ccc6b366c359b36003ad36365a1e707631d9ad1acd683d3a0ec61d5a3b0eccd8d9a6c1d9b03b1c766b0ec075a6b0f30e63acd5a35a6cd07b1d07630eb34d9a1d9b0759b0ec0738ad366c6ce61d3a1ce274e8e9d0e710d5a6ce636730e9d0e713a74763b073880
  decide +kernel

theorem part_llrlrlrrrrrlrllrrrllr : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1e33935cb91d2e4e5a1d8ec3b1d8399ce1cce706cb64d96c835a6b46b4d68d9b1b35806cec71e38763398d69b61b4db01ad36635c6b1acd98d99b3006e5395a8ec761d8f07339c399d8365a9b2d41ad35b0d69ad1b358d9ac03cce6359b4ec369d80d99b31cb363666ce1b38d9b000
  decide +kernel

theorem part_llrlrlrrrrrlrllrrrll : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.r.l.l (by decide +kernel) part_llrlrlrrrrrlrllrrrlll part_llrlrlrrrrrlrllrrrllr

theorem part_llrlrlrrrrrlrllrrrlr : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6be71d8738e0e71c7386b4d83b1e61d8f307339c399d835a9ad01e9ba761d3b01e3398d66d3b0d9d801ed8e3986ad9b0763c3b1c3671b86b4da03bd3b0e9c0d66e761cec003dc4dce0e9e1ce1ce3a701db761b81ccd399a6ba35d007cc7360f36e3635b1ad801d66a3b0e4d8eb471c9356a6b366c367360e9c394d9b31b39874e8686ad4d9b61b873869b398d9cc3a70d00
  decide +kernel

theorem part_llrlrlrrrrrlrllrrrl : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.r.l (by decide +kernel) part_llrlrlrrrrrlrllrrrll part_llrlrlrrrrrlrllrrrlr

theorem part_llrlrlrrrrrlrllrrrrl : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6f3b0dc0db66c6cd86cd8d9b00fd871e307e38e3c71c03766c7361b3607e33980ec76c1d8f078e8e706e8dd0d9b07336371b0d9b1b8d83b1d878ec0d761aec1b360738ce1e2e4e5c8e5c9ad0f1c7878e38763a3b1d0758ecc3ad1d839c7380e761cec1b63b0e474e8d81d8f0e7839c738371b1ce0d9b1b8d86cd8f1b073b0e7606ec3760d9b039c670e59cb91ba38f18ec7476381cb935a3b31d87663b0738e701bb0dd0ec7618e9d1c0365b361ad8db0d9b06b9c61b1ccba71c8dc7873874eb0e9d80dc5b346ea374366c0e71a706cce71ce0d8d8e5738e8e9d06e363666c1ce3381aae654f38669ae70d34356aa798cd3ce19a0f1c0
  decide +kernel

theorem part_llrlrlrrrrrlrllrrrrr : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7b88f0ba7873c1ce3706e3639c1ae7186cd8db58dac1d8e31bb0dd83b1d181ce2dc68d9730d728d9ec74394dd1ba1d3880f266c738d9ce3073b06b5399798cd0da5ccc390
  decide +kernel

theorem part_llrlrlrrrrrlrllrrrr : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrlrrrrrlrllrrrrl part_llrlrlrrrrrlrllrrrrr

theorem part_llrlrlrrrrrlrllrrr : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrlrrrrrlrllrrrl part_llrlrlrrrrrlrllrrrr

theorem part_llrlrlrrrrrlrllrr : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r (by decide +kernel) part_llrlrlrrrrrlrllrrl part_llrlrlrrrrrlrllrrr

theorem part_llrlrlrrrrrlrllr : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r (by decide +kernel) part_llrlrlrrrrrlrllrl part_llrlrlrrrrrlrllrr

theorem part_llrlrlrrrrrlrll : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l (by decide +kernel) part_llrlrlrrrrrlrlll part_llrlrlrrrrrlrllr

theorem part_llrlrlrrrrrlrlr : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7b88e3d69e633da3a1a1af3181e63a583e9d9c1db1c730d5b36073ce361e71ce01d4ece0de71b007ae6c36c0f8f6609da5ab35b61b873835a1b2f272e706d003d3c31e1fc864f69d361b600dd46e865bcab9c50dd5a836347475668bb1363b3634d9b1ce0d5ce21d569b36366c366c0ead69b1076699b3639c1ae643ce393668d9a6072d69365a83596f18dd08dad1b5a15b5a36b4286acdda46e8633a3b3636347569aa1d663b06d3686e8dd0c74e2b6b1d6140d69d273e48b9c335738a1b8de1d0e96b50739688
  decide +kernel

theorem part_llrlrlrrrrrlrl : start.l.l.r.l.r.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.r.l (by decide +kernel) part_llrlrlrrrrrlrll part_llrlrlrrrrrlrlr

theorem part_llrlrlrrrrrlrrll : start.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x762e4f28cd9b1b3706cd86cda8eb0f470e6f06b686e3b01ad5ccd0395aec63e23a4d69ae986d8e8395d9638e43643b8e39371c3ca391f2943671b63a3a36c70e1b38d9b86cde0734dc6c1b370d9ba06ce39371b3806b98f4a4dc66ece0e1b37461ad63b28e9366dc1ab561ad8ea0d5ca06b671b386e38e4dd8706ba83e3a2d9d1c8f4a3903ad9295e52b99a6b4f2361aba661d0ead928f4a4750
  decide +kernel

theorem part_llrlrlrrrrrlrrlr : start.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1cce92e6c6d1da4f2139f3066b94ad96ce1b8d8d9b06b991b0d56ccd9c34e075389acd8dd9b06ccdb5a36b40371bce3a7403a7197638cc66bb0d74366c39c4d69b361ad399b06b4d6874e30d86ae54b71b1b361ca6b4e66c35a73360da6d0e711b0396b99331ad94728369cce927579331b839939f219ad4b671ce1a6cd6c39ad0e70d1b0d95b4e3973834d81b53a340d7a93d22bab9c52757329149ea55d5aa4f52290
  decide +kernel

theorem part_llrlrlrrrrrlrrl : start.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l (by decide +kernel) part_llrlrlrrrrrlrrll part_llrlrlrrrrrlrrlr

theorem part_llrlrlrrrrrlrrr : start.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b8da3c6755ce0d0dcd879c360e56b5275a63d22ea43dc61ee366c3b807c5b88f90fa36b30e6d0e6c7381dc71d31ba3670073e65cd035b38b7466e38367501e8d6cad83d1ae715b36730ec03c7b8c1ccee389e65cd006b4d728b66d3a1b46cd9b43cc1d0ea56cd34d99e4c6c23ad27a43ce33661d1d9cc3ad83b1d835b3072e4d728e8d9ad93a1ba46cdb86d437381ad41ae5a4dae620eb5265cb699ce13ae523a40
  decide +kernel

theorem part_llrlrlrrrrrlrr : start.l.l.r.l.r.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.r.r (by decide +kernel) part_llrlrlrrrrrlrrl part_llrlrlrrrrrlrrr

theorem part_llrlrlrrrrrlr : start.l.l.r.l.r.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l.r (by decide +kernel) part_llrlrlrrrrrlrl part_llrlrlrrrrrlrr

theorem part_llrlrlrrrrrl : start.l.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r.l (by decide +kernel) part_llrlrlrrrrrll part_llrlrlrrrrrlr

theorem part_llrlrlrrrrrr : start.l.l.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1e657a2ed69b461c39796303a8f63a2ec475683dd1ba0c7ce28f40d56a6cdd0ad5a963c56ad4b039d721b1e3cb4361b5ac83657646ab0ed363b1635a687a5ad19ab35a341ce0
  decide +kernel

theorem part_llrlrlrrrrr : start.l.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_llrlrlrrrrrl part_llrlrlrrrrrr

theorem part_llrlrlrrrr : start.l.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlrlrrrrl part_llrlrlrrrrr

theorem part_llrlrlrrr : start.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrlrrrl part_llrlrlrrrr

theorem part_llrlrrlllllllll : start.l.l.r.l.r.r.l.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x74e8d8ec4d5a366c6b56a1b358d9cc1d9ad0ee4741b4e366366b03a746c7626b46b5b3236b66435d98c6bb183ad4d6a1e4e8359ac0e9ac5cc9ab51d33a62d6935a0ed35a368db1b0765a1d69cb46c7336343a86cd839c6b387339c16cd8da9b4366c6cd826cd8d68ae6731cce611ce358da7435366c6cda1b3636136738d3ce06cd98573369ce30e66cd8306cd8d8b66ce1b36135a6c56ce635b08d65b638e49ada358ae66ce1cce840da69b4cd44
  decide +kernel

theorem part_llrlrrllllllllr : start.l.l.r.l.r.r.l.l.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd8ec39c369b46d6478e0f46c75b1c367641cecd073b6703706b4d5a365a369b46b0356d50e9b31e71a39c684d996cd89ab646cec39d0e761b60e6c709b2f29d1365b236666b38c733399846cba4d63d19a6b4d1395b389ad45b339c4e65ce2274e2e991b333a38d99ce36706b439c66ce67383421b4b671c64e96cb9935b223599b26b2d3366749cb440d65a6ce370b5b11acd69b0b711ad35a3596c84
  decide +kernel

theorem part_llrlrrllllllll : start.l.l.r.l.r.r.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.l.l.l (by decide +kernel) part_llrlrrlllllllll part_llrlrrllllllllr

theorem part_llrlrrlllllllr : start.l.l.r.l.r.r.l.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7b386c6ad358db619c9a87334d9b0e7072e4dac359c0d654dcb2dc6c6c4d9c6c7385b36366c36c6d8239a6acd9c6c90da9b32d9c6c47341a8
  decide +kernel

theorem part_llrlrrlllllll : start.l.l.r.l.r.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.l.l (by decide +kernel) part_llrlrrllllllll part_llrlrrlllllllr

theorem part_llrlrrllllllrlll : start.l.l.r.l.r.r.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6d35a8e56a9ab994371b4da0e4b5a9acd586d35ac14da9d1ae714e66a1ccda9d07385ab53569ab4356a6acd5a0a3666ca6ab5946cd5356ca1ab4d6a8da6b650738e16ad36568d95a9b2b54359ad1ad355a0a6b594d9b1a8d6ca6cd8d435aa6cb51ad53671a0da6b473682d9b15a9b362b51acad94d9b15ca1b2b536695a8d95aa6cad94190d9b1b857368dc29b398db0ad9b3586cd851ce366d4366e0cb5b1b3586cdb053a71b4d686ce706e385acd568d69aad435b1b358282
  decide +kernel

theorem part_llrlrrllllllrllr : start.l.l.r.l.r.r.l.l.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6ea746d4db21d3a36a7641b8e70e71ce81b363983733698e674e0d731ce8d830d666b317389ad1ad4d6c8d6a6b6435a9ad91b63393536719b20d9ad46d35a86cda8da6d40db1ad61b3606b2e5335a71ad386d3a35a741ad335a6b0f271b64e81b63c03a747387626ac76718d9b6363643a9ad9c43a9e71b1c874ecc83ae5365b21d6cc8ed0369c6d386ce369c074e34ec4d8e9ad1d36873a39c1d96c9ae43b1e06b4d603b3639c371c3661d9b1cc738d8686cdc7361ce39b41b36366c1b3636c0d6cd35a9ad0ea71b53a8366d46cdc0db1c0765a6c3b36c39c36c70da683b2d3479c6e1ce1b36361b34036a74c6b537260
  decide +kernel

theorem part_llrlrrllllllrll : start.l.l.r.l.r.r.l.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.l.r.l.l (by decide +kernel) part_llrlrrllllllrlll part_llrlrrllllllrllr

theorem part_llrlrrllllllrlr : start.l.l.r.l.r.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x766c7386e38366c730eb4d730da6b4369ad1cda06cd8e70369c6c9ce39d0e66c1b35a366b43671b81b358d8da4d731b61ad8d672b41b4da369b40d9ad1b35a1b38dc03671c9b346cda366c39b0d9b46cda1b8e073a370e4d99a39ae47963672e41d93b23ac7671b301db0e7606b4d6a35a9ad9c439b1cda00ece36351e6c6c731b306ce71b1b361ce360d9b36366c39b1cd8366c7301d634ecd1b343ad1ac766c730e71b00d69b362e646b664dac86b3596c8da6d40db195cce9c366c3926b5362d9ce1ad87246ce636c3c4b6a746d35a1ce39c1cd8f04d96ce1ad916d38da6b4399ce0d9b1b6086d95356ca8d56cd8e29cad9b1b1c907363c0
  decide +kernel

theorem part_llrlrrllllllrl : start.l.l.r.l.r.r.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.l.r.l (by decide +kernel) part_llrlrrllllllrll part_llrlrrllllllrlr

theorem part_llrlrrllllllrr : start.l.l.r.l.r.r.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x799a6c3b8cd3582ea7544d6968da65b39c398c6d32b67386cd86a1ab536c71b1a8d9c6c725cd6371ae0d9d839b1c41b53728da9ad99981b88f38b64d61d5a45d53aa26ad1b4d9b0d9c2bc714d9ad1ad355a1b39b05735a36d0a366c6c6cc56b4d8d8a6b4d95aa366b4366b1b360d2d9ac6cd686b6366c143956a9cd8e2bc7146ab54dc6c6c56cd8d8a08
  decide +kernel

theorem part_llrlrrllllllr : start.l.l.r.l.r.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.l.r (by decide +kernel) part_llrlrrllllllrl part_llrlrrllllllrr

theorem part_llrlrrllllll : start.l.l.r.l.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.l (by decide +kernel) part_llrlrrlllllll part_llrlrrllllllr

theorem part_llrlrrlllllrllll : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b365b0
  decide +kernel

theorem part_llrlrrlllllrlllrll : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1e8e39ac39f303a9db306f40d66b1ccb646cd683670e7991b3687358f319e70c1cea39d439d41b364d69a8635ad346cd8b56c9ad11b66c36c37360dc9ae61b63621cf30d6b3237cc1b670db0db106b358e716c9ce2e435a6b46b4d95a816b34cd36658d9c69b8d86c5acd8da6c2c399a6c9b93647358ea744d6d386d9b41b20d66c6ccd8d8b99a661acf3863669cc9b3640d69ad1ad356a08
  decide +kernel

theorem part_llrlrrlllllrlllrlr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b2d3356939b31b363660ece1d1b66c36a0f36639b41ce3b31c0d6b1ad686b636c0d969b363364d6c6e16c87664f3236b4d89b9c41d9a5ac9b36339b10ea751d993b36206d368da6c0d9b1b1b61cce61b363639b0da1b4e34e5cc369b1b360d69ad1b361b3366b06cd81b3634e66cd81ad358d9b0d99b319b360d6a6cd17334d9c6c35a36606e34d635b61b61b34d9836699b366c39b0d68366c6a6cd8d9b0366d361aac6b4d68d9c366c66cc6c6cd806b3568d69ad0d66ad1b3581b34d8cd935a6b46b6866d2366c5a6b4359a5a9b2d91b4d8da6c34ce71b19a0d696d8da31adb11ad362e713996c86b67137388d99a999ad2e640d69ad1b3635a0366c74e270
  decide +kernel

theorem part_llrlrrlllllrlllrl : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.r.l (by decide +kernel) part_llrlrrlllllrlllrll part_llrlrrlllllrlllrlr

theorem part_llrlrrlllllrlllrrl : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d399a6c8d66c5ab6636690db8d873706d46b98e66ce0d9d98ea039b46b5a691dc638db361b61b50359ac738b4dc5a1acd635a6ad04dcd86c69b2c6ce398d6ce0e4d6961ce39353733986c68d71ae1d3a26cda6c3733683641b368d66c699b36330d679c31ccd364db361b1b206d8d9ad04e65a6b986b53646b5366c47368dace86d66d039cda06b358b56cc6b48d969ad1b53235d31ccd9c1b39c46da35d31ad9c406cd8d966b0d66b1b8b365816b399a34d66b44e95ad6236d1ce89b98d6ce0e4738b74683671b1b36361b16cd8da6c2c6ae6638b59acd851b8d63b31d1366d386b66d07323747385b935cc3640db1b35a08
  decide +kernel

theorem part_llrlrrlllllrlllrrrl : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cc
  decide +kernel

theorem part_llrlrrlllllrlllrrrrl : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1cccda71a3671b360d8d66c731acd68d9c1b18d6b1b361733369c730db08d6a6cc5ccd39c68d9b11ccb4d73236a710da74731b2e61b4d8d9b06b35a366b0d99b3583686b3a668da6c6d360d69b47386cd8b69d06cd81ad9b0e1ab663668cd9c6c6ce3986c68d69b316b399a3673083569ab1ab3586b395a8d5a6ad0366c6cd8719b362c6b3635a6b0cb6c51b2d98d96c8e4d9b16359b2d1a6d8a1b3636c33664d69ad1ccd686c6cdb0c366c369b1ad361b19ce39c331b38e6366c6ce0d8cd9b36160735a6b40
  decide +kernel

theorem part_llrlrrlllllrlllrrrrr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d8d9b1b0d9a8d9b0d69b1b334668d66d1cc6cda3670738e706d3686b58d6c35ac6cd838d9b03a6726b3986b66c36346ae663668cd9c731b2e706c83671a69b35b0db0d66b06b34cd9b387361c1b36364d69ad186b5a6c35a3969ac6cd86cd8e36634d9b00d69ad1ad3586cd635a6b40d96c9ac6cd8b36586ce70cd98d9ac669b34b06cb66c4d68d9b169b2d0d73626d1acd4b4d5a06cd69b40
  decide +kernel

theorem part_llrlrrlllllrlllrrrr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llrlrrlllllrlllrrrrl part_llrlrrlllllrlllrrrrr

theorem part_llrlrrlllllrlllrrr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.r.r.r (by decide +kernel) part_llrlrrlllllrlllrrrl part_llrlrrlllllrlllrrrr

theorem part_llrlrrlllllrlllrr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.r.r (by decide +kernel) part_llrlrrlllllrlllrrl part_llrlrrlllllrlllrrr

theorem part_llrlrrlllllrlllr : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.r (by decide +kernel) part_llrlrrlllllrlllrl part_llrlrrlllllrlllrr

theorem part_llrlrrlllllrlll : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.l (by decide +kernel) part_llrlrrlllllrllll part_llrlrrlllllrlllr

theorem part_llrlrrlllllrllrl : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d8ad36b15a395a6d2b43a66e85a6b4da396b42e45b39a2b5399ad36856a0
  decide +kernel

theorem part_llrlrrlllllrllrrll : start.l.l.r.l.r.r.l.l.l.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d68b4d5a6b351ac8d6c6d0d6c71c9ad368ec65d3235a6b41b4d8359ccc6b70db06b6399a6cb981b3635c366b1ad81ce39c39c366c6cd86c3731ad9c1cec1ad98d9b3683701ad335a6b6358366c6d1ad35a366c0d9ce34dc6d81b5336c9b64399d3a01b4d86cd3635a4d5b31b2d35a0d9ccdb0db06cda6b980d9b33635a46cd9b6c36c035a72b47663b0b9c4eb51d9ac173886cd68ec719ce2766c38cec71030
  decide +kernel
