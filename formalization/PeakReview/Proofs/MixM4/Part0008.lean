module

public import PeakReview.Proofs.MixM4.Part0007

/-! Mixed root 4, leaves 156597 through 175893 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrlrrrrlrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1e38e70db1ad86c3a745b38d86e3a70e70399b1ccd8738b59b0e716cd80ecce661ab666cc0ea74669e370e70f1b1d8ec06cd8d98e6c731cd3981d968ecb5035770e8e760f61dc1b81cce63c5a369b1cc731d2e435a6ad1e63398d9c5a835a6b46cd8d99b301ce2d39c731dc38e9c0d69ac7334d686cd8d69ac1ad366c6cd8077168d9b1b361b2d6365ac0ecb646cd366c35a6ad01bb6876c1ce876672373660c359b45b3626c6d8e3b186b5a2ec35b45d0d9ac1b8d8cd9b135a366c6cc39c73866cd89ad1ad3636c366c7600dc5766c3c3b1d0ed8786e06e2d358d6c5a6b43569b1b38b4d60d669b36366c039c6c738d873a2e66c371b87381ccd8e66c365ad1b2d9a00
  decide +kernel

theorem part_lllllrrrlrrrrlrrrrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x75ccd86b3b26cd81ba1d4ecd0c35ad19ad366c6cd81b368cd9b36366c06eb0dd81d8b59b36360db45b366c6cd80ece61d66e01b33b18e5a3663a76474e86ce0d68d9b1b361ab8da1b36366c359ad06cd3663663569b03969a99cb98e5c8c6cd8d9366c6d3606ad935b26d9a00d5d674d983ace703a75836ccd986af26cc1e06cda2d9b34d60d9b16d68371b836d16cd9a6cd06b62dacd06e8dc0e7473866e3631ad1b34d9a366c35a6c359b1b1b3606cb64d96c8ce74738635a366c6cd1b3586b4e706b36398d9b0036c6d86c753b431bc39e0e70dd876078e370ec6d863787387387c370e700
  decide +kernel

theorem part_lllllrrrlrrrrlrrrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1bb5a1db41cec1b666cc35d3660e0d9726b6466b4d9b1b36072d93723366d9b01cbac35d81acd96c8cd69b36366c0d69ad919acd9b1b36039ec1aec073a370d371b1a39973239cc6c7370d83b276474ecc1b4e1d4ecc39d60da70732d9c46cd8d9b0d9b30d9b1b361b60d9a6cd1b361acd3600e716766c3b4d83b61d83ad6c8766e074ea06b4e8b67136366c6d86d8ec0d69ae466cd69ac1ad35a336d06ba35c0d9c5ca6b46ccd9b073a370e6371b1a35a8e7386c738d803c71b1ec3c39d074ec2dd1b86c39ba1d3c1ce0738d8e71b0e9d85b8d8d873a2dc71b00
  decide +kernel

theorem part_lllllrrrlrrrrlrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l (by decide +kernel) part_lllllrrrlrrrrlrrrrrll part_lllllrrrlrrrrlrrrrrlr

theorem part_lllllrrrlrrrrlrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d968db6433a7513ec1d3d81ec3d81d969ce0fb03b686d80d6c6ad86c7658ed0c7370e9c3b61c3e873c1ec3c03b8b47a7619b20d5b2d3c70d99a78e0e9d60eccd986db306e06e8aeb39c1f076c3b06b98d5b0e9d406ea0
  decide +kernel

theorem part_lllllrrrlrrrrlrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.r.r.r (by decide +kernel) part_lllllrrrlrrrrlrrrrrl part_lllllrrrlrrrrlrrrrrr

theorem part_lllllrrrlrrrrlrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.r.r (by decide +kernel) part_lllllrrrlrrrrlrrrrl part_lllllrrrlrrrrlrrrrr

theorem part_lllllrrrlrrrrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.r (by decide +kernel) part_lllllrrrlrrrrlrrrl part_lllllrrrlrrrrlrrrr

theorem part_lllllrrrlrrrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r (by decide +kernel) part_lllllrrrlrrrrlrrl part_lllllrrrlrrrrlrrr

theorem part_lllllrrrlrrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r (by decide +kernel) part_lllllrrrlrrrrlrl part_lllllrrrlrrrrlrr

theorem part_lllllrrrlrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.l (by decide +kernel) part_lllllrrrlrrrrll part_lllllrrrlrrrrlr

theorem part_lllllrrrlrrrrrlllllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ada6b60ee0d6cd8e6730766c0d6c669b3638d90e6b61d35ac37307391b68e6730d9b1ad35686cd69b40e6b4735b0db01b371b0e66b30d731cda1ce363ad86e1e380e9ad1b4ee20e71b1b8d86b38d67078e36d1c366c6ce60db361bc1d8e1b668dd0ec6c06cd8d9b0d6c6ce1ce3639c6c00da6b46e8666ce2c6cd8d9b0d69ad833ba0e71b161ad35a35a6b433366c58d6c6b46b635b067a706cdc3306e38b535b61b619b38c35ac371b68737066ce31b5a36b436d1b56a0ce71b861ccd3b686680
  decide +kernel

theorem part_lllllrrrlrrrrrllllllrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b68ea6b359a0e6da0dc639ba1b868d6b1acd61ab4d9968e71c9b1d38e4e6074da36b46b396681e3b0dc1d368d6a6b3583673683670371c9a6e3a6bc60e6ad61e90de1c835ad1b2d359ae619e306b4d68ec6731d9a34e981cd5ce2e50dad1aad4e99b19b370c0738dc1cd6b4369acd683751cd5ab40d9c1ab4d9968d99b4d68726b631ad366b0d9b0db183569b32d1b5a6d0d98ec635acd986cd8763035a6b46d8e33998e6b46e1a6ce306b4d68db1c7319ccdc31ad38e634d9ce180ec761cf035a9cb4d9a1ab53669ccd06cd59ab4366ce2d366c5a06cd81d38d6c6cd6780e9b46e703ba18e669b4733366c6c3696c6d86b3636c06acd58d59acc35ac71ab5a35a06b5b1ccec60e9d1ad00
  decide +kernel

theorem part_lllllrrrlrrrrrllllllrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b335786b0d66b1ae358399d3874e8d78c6b40e6c6e0ec6b472d6b40d9cc6cd86d8d9d381c9b740d99761ae1b362ed0d706cba358d6c5d46b06b635a35731ad0d770c6b91abb18d6c06d368d9b06cd8d9b0d6c6d1ccd399b01b33598d666b30e673874e369c0d9b0da6c6b66c0359a9acd61acd4d66a1ae6368d74c6b435d1ac6bb0d606cd8e706b4da359ad1ab35681b36366c399d387339836636d3681acd63966b0d66a6b3435d31ad1abac635cc1adb0d70d5b61ae80d9b1b360d9b1ad1ccd3a71b0d5a9acd40d66ac6cd61d38da70e66ce06cd873366b1b3600
  decide +kernel

theorem part_lllllrrrlrrrrrllllllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l (by decide +kernel) part_lllllrrrlrrrrrllllllrll part_lllllrrrlrrrrrllllllrlr

theorem part_lllllrrrlrrrrrllllllrrllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d9b0de0f1b83ad1ae874d839c6e86b874d8dd0d9b0371b66c1b6d06b4e6cd836d681b4d8d9c35a6d1b3836c71b63c06b4e36731cce60dc6c6b66c6cd80d6cd8d9b06bb3603669b36366c1ad35a35b34d9a06b669ac36675a00
  decide +kernel

theorem part_lllllrrrlrrrrrllllllrrlllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b3366c73398366c7361ad9b1b36035ad8d9b06cd8db36035b3636686cd98d9b0d6cd3581b59b0d9b1d603b361b361b363b3636075a35a37660766c366c35a6c7669ac0eb1ad1aeb00d9b1b39873639c6ce06d35a366ce606cd8d9b0d9b46e3639c0d69ac6ce66c06ccd9ad1c35b8c35b31b43699b358e87335b1c1b36635cc0da6b61ce6c1b8dc1b3358d9ad60d9b601ce39c36371b61b8d8397272e472e46b4c6cd8d8e6c6c0d9b1ad1b38d9c371b86e3606b5356a366c35a6c6cd8d99cc0399b1a6e38e61cb4d68e5a3598d9a69ccd81b3358d9c731ce360d5b1ab61ad35a1ad366c6cd800
  decide +kernel

theorem part_lllllrrrlrrrrrllllllrrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l (by decide +kernel) part_lllllrrrlrrrrrllllllrrllll part_lllllrrrlrrrrrllllllrrlllr

theorem part_lllllrrrlrrrrrllllllrrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6d8e5d83b1b8356ce36706b4e8d7339c06ba743667700f1b61ccec1ce370766c366c366766683b46d1bb00e6735b06cdd06ccd9c366e360e6c6d9b01d2cd6d8c6e46b93a0db1e1ae6370e6c0733670d96b98366d8db072db80dc6e1b1b3636c1e4e8d723639c66cd81b6368d9cc6cdc6c0e6d1b87335b1b360039c6c768dc39b06cd8d6399b86b81b638e6e61b60dd2c73371c0dce1bc1b63c1ccd366c6cd83671ae67380d6d36c1bb800
  decide +kernel

theorem part_lllllrrrlrrrrrllllllrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l (by decide +kernel) part_lllllrrrlrrrrrllllllrrlll part_lllllrrrlrrrrrllllllrrllr

theorem part_lllllrrrlrrrrrllllllrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6d36730db68761b6cd83b680d669ab361b2e358da74726e1ccce06b635b0d5a733351b3980dad8733b1c1b358d59acd439c6d8da035ac78e36c781ae6cd836d6c0d66d8e71b06e6cd8072ce358e9c69e1ace0e6d1b686d8e1b706ce39386cd8d6cc35b1d0dad60d9d1cc780d672b46ce61b8e3939636d1c731b38d0da71b9c3601b36730ed8786db383b80d69acd1b33358dc671ac1ad35a359cb346ce600
  decide +kernel

theorem part_lllllrrrlrrrrrllllllrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l (by decide +kernel) part_lllllrrrlrrrrrllllllrrll part_lllllrrrlrrrrrllllllrrlr

theorem part_lllllrrrlrrrrrllllllrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cf1c36a3671ce70d86dc3b0e669b366c1adb600da66ce6399da380ec71d8e1ab1cdb1c36c3c6d361ce7035a6c6cd9b07339b3606b3635c6cd8367366806cd38d9c6ce1b6c3b0db61d803d36879c1dc6c6cd83ad8d81d33a61d38eb1c35a1e6731b360ecd8da0f38e6366c1d9b1ad03a71d4e83b31d1d668e86b40
  decide +kernel

theorem part_lllllrrrlrrrrrllllllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r (by decide +kernel) part_lllllrrrlrrrrrllllllrrl part_lllllrrrlrrrrrllllllrrr

theorem part_lllllrrrlrrrrrllllllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r (by decide +kernel) part_lllllrrrlrrrrrllllllrl part_lllllrrrlrrrrrllllllrr

theorem part_lllllrrrlrrrrrllllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lllllrrrlrrrrrlllllll part_lllllrrrlrrrrrllllllr

theorem part_lllllrrrlrrrrrlllllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6e70e399ad8d7306ba740e669b3b1c3730db1c0d9b8e1c6e8e6768f035b1b35986ce740dd1ba3a07636c3a66b5a0dc70d99ce3706ce366e1ae07336d1c39b98371b1b4dc36c6e01ad98d9b383cc6e1ad39c6c00dc659a9ad8d9b0e6e60e4dc39b61b8661d35b0dd0e4cdd1c66366b351ab4d5a86ce9c399ae360736361ae9d41ad8d9b0e9ae60d381ab6c719ca35ac3a65a6ea39ad6839ba83939ba1b861acdc6680f8c6e6687935d36c36750e41af156a3956a74d8dd0ccd50ea66b95a3a80
  decide +kernel

theorem part_lllllrrrlrrrrrlllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.l (by decide +kernel) part_lllllrrrlrrrrrllllll part_lllllrrrlrrrrrlllllr

theorem part_lllllrrrlrrrrrllllrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1cd8dc2d9b135b1b16cd88d9b1b3616e3626cd8d68b66c4395a9b38b51b4d8b671366c5ca0
  decide +kernel

theorem part_lllllrrrlrrrrrllllrllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1d35ce0dd43a6b986ec837473572b41cdc0e5c9cb90e69b1f0e8dc1b36363666b1e6381acd63666c9ce3350d69ad35a0738e968e746b635b03b1cb5a1cd6c039c9c78e1d70eb8361ab9c6728d9b866d31ad9b0d35b8606b3668f16ba63720d6ce1f06cb5b1b36835b3601b53569b3633710d69a9d8ce4ec6720db95a1b395a7338ce501e4e5a37643a71bad8839b1b1e5356b437940759a3b0cd3d1d386d878e4f075b0eb074b56c78d60ea69d9b03d987b00de19b8c6d8cdb11b4e3663b2674c1b933936719cc8db3619d26cdc3366c40f6169ca7338d8e67383a671b1dc33b1c074e8e5a3a746b4399ad1d38e5a00
  decide +kernel

theorem part_lllllrrrlrrrrrllllrllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d9789cb60d5b1b3986d36399cc1cd5ac36b1ad399a03b27358dc3a6b46ea03578e36366359b1cc7638e639c0756c6b361cb639c6c03cb316cd8e68e698d69b1b34d9a1ad363a674c0759ac6cd86cb56a6b601d5b38d8d66c0ecad9b1b3600
  decide +kernel

theorem part_lllllrrrlrrrrrllllrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.l.r (by decide +kernel) part_lllllrrrlrrrrrllllrllrl part_lllllrrrlrrrrrllllrllrr

theorem part_lllllrrrlrrrrrllllrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.l (by decide +kernel) part_lllllrrrlrrrrrllllrlll part_lllllrrrlrrrrrllllrllr

theorem part_lllllrrrlrrrrrllllrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6ad68d5c9ab4366d68336a6b351b618d699ad26d336985acd58d9b08e5726ad1b2e4d686b4d68d69ad066b4d635a6b0d5a6ad0c6d2d9369748b566b1b3610dc716cc9ad362e6c6c46d635a6b0e6c339b1b8635a6b45b3635a20
  decide +kernel

theorem part_lllllrrrlrrrrrllllrlrrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1d36ccd6c396cd81b666c6ccd6c075a3a3b31d903d8f0d87b3639c1e3c3a701b50d9973363c71b81b3635a1b334d6d1ad9a0da6c1d34ecb46cc1e71c68d9a6b43b363661ad360dd2c1b36399c6b60d69ae3583670db1ad9b0736d06cc369ad1b5a19ab6635b230e71d1ce1cf074e63a686a6b59b0d6cd836cd61b5a6b40d986b4d35a33666c9b335a6180e7515b66cc6d873683a6d638ec0ed9ad076d036ccb59ad1ce36074b6669b3636b4075a63b33406cd8d98db1b60d98d676c18eb35a1b31d68c3b63661b31e63474d98ea98366d686dc19bb1c31b35a36c3369b461b66c36b436b46d5a8336cd8e6c18d69ad1ad35a19ab58d6c300
  decide +kernel

theorem part_lllllrrrlrrrrrllllrlrrllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x76730e69b60f66c1ed80f9a1f381d3b320da6e19b8e31b6c39366e1c86b66c36e0d9ae636c1adc6c06b9b0e4d9ce1c8ecc6b8766c367039c6e35b06cd9b41b8d8d6366d873c3780db1b1ce367300356b631adc46ce356ce7038d6b741c1b38b73868d5d8c35b1e63986d1aecc381d4e8db638679235b8e27946cce71b361b3a60e3736370700
  decide +kernel

theorem part_lllllrrrlrrrrrllllrlrrllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x75b8d83ae703b4c7666c0ecc766686359cdb06cc6cce6e0e476371c36b646ce074e371b360e6735b0366c6e3706d8e71ce06d35b0d9b398076639c6399b3836e3661b8e1ccd6c6b6035ccdc34db1b6076633671b31cdb07366c3674e00371c6ce6d81e472b66e1a1b39c366c366ce1b371b03a761ce839b1b1ccdb1ad81ce3701cd8dc35b636c0dcd8d839b1b19ae9d0d9c0d696cd9b0e66c1d8e8e9d06ad68eb46d0e71ce01b71c33ca3731b69c1d3b07272e6d1b0d0d6d38c746ae6d86c61b35b1b436d0f47a0e53671ad68d9b0e9b97206ce00
  decide +kernel

theorem part_lllllrrrlrrrrrllllrlrrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_lllllrrrlrrrrrllllrlrrllrl part_lllllrrrlrrrrrllllrlrrllrr

theorem part_lllllrrrlrrrrrllllrlrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.r.l.l (by decide +kernel) part_lllllrrrlrrrrrllllrlrrlll part_lllllrrrlrrrrrllllrlrrllr

theorem part_lllllrrrlrrrrrllllrlrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x73938e670ed875839b38e70739781db35a0edb00d5a9ad1b4d8e726d06d38cd9c63c69b8d0d6e386e61ad731b0d6e3803a5d1b8e33646b71c335b388d69b398737306e31b3371e0e41ab568e5d1b8e2e90359b1ccdb1c1e336c3c6783ce34799c06ad8d5b30e569acd46e638e74e1b407335a3ca7472e70e3698369b39680e9d86738c7398e730ec7439b36636c1cdac6e076c3b806d8e3939c6365b2366c6cc6cd9b06d8d86b66c36e0d9c1dd0d36d47303569b46d8e39371c639974e2078e370eb47618e66c74e1ce5b0f1ac3ba1dc03999a72b46b4db0d98e5b18d6d8726d38c1b363999a7333500
  decide +kernel

theorem part_lllllrrrlrrrrrllllrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.r.l (by decide +kernel) part_lllllrrrlrrrrrllllrlrrll part_lllllrrrlrrrrrllllrlrrlr

theorem part_lllllrrrlrrrrrllllrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x799b863718e9ae1cb876673a0e733701d67439b83b36361e6b01cb8e35c8e66d1ba386ce38dc60d9c7386d986ce2e68766c6cd83b1d1d3b035b35b0738dc00d7b0f0e743a761c1cb8d639b87360e671cb87b0f0369d1cb38d9872b98d68d96d86d61b8e00eccd91db30669cd9b361b60eb1b58e0e743a5acd98d9b0794d9b1b60763b01ec3c370ea74639d866cd8d9c3671b381d4d9ce0ea6cd83b8700eb474d1b1a7663cd0cd6747339d06b5b81b35b0dcc6d0d99d8e036b3b307533b307cd83d8078d8e9d0e998ec79866b5b0db60d99d86e81ba33746e1b8d807573661ab9c1e8753b230dd6c3b0ea760ec76180
  decide +kernel

theorem part_lllllrrrlrrrrrllllrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.r (by decide +kernel) part_lllllrrrlrrrrrllllrlrrl part_lllllrrrlrrrrrllllrlrrr

theorem part_lllllrrrlrrrrrllllrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lllllrrrlrrrrrllllrlrl part_lllllrrrlrrrrrllllrlrr

theorem part_lllllrrrlrrrrrllllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lllllrrrlrrrrrllllrll part_lllllrrrlrrrrrllllrlr

theorem part_lllllrrrlrrrrrllllrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b2dc726c396e36753a1d8360dc6e386c79ac366c39b381ba374760e379c1cce9d06b670d66b0e761b5367301ba37479d003a9d91b2e6b61b87272e4365d9396d8e0d9d4e83751cd6b41cdd0397620395b92e46b66335a35cd8d866d98875395b92e40
  decide +kernel

theorem part_lllllrrrlrrrrrllllrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6e4b6939b5a1b867370dc2366736b0dc19cb71c31cce5c8e9d1cb90da9b3968336d46d5a8737060d69cae51e4b936c6c5b8e20
  decide +kernel

theorem part_lllllrrrlrrrrrllllrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6e8e34de471b8e0d6c356b51cb9399e21cd6b41cb71c399b68ec0ec9b8b71b46e01b6a39ab95a839b81ba8f0dd1e0d99ba8e0356b46b8e5a1cdad06cc6b98db0eb272dc6c0dcc733a7073681ba8e3937471bc8e074ce639a7343ac791e3b80d5c9b32e51aae9359a6cdc30399d8e1b586b8dc39b1cbb073370369c6b668d6cd80366ad369b19ce21acd5a8dc6726b36c3718d9b87206dab439ab4e657280e5733c61cd363a73907568e5c9b38b6641ae70dac3cd8dc1b38d9b46b601cda363572e46b4d9b1c6cc1d35cb400
  decide +kernel

theorem part_lllllrrrlrrrrrllllrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x74d6c3a6d8371c371ae61d8d6c39b40d9c6ce1b8dd1c0d999b363d8783c6c78f01ada366ce0d69b1ccdb1b6039acd9686d635a734e601b8e9d1ae35d30366ada1b61ad63674e0ea6b5a00d99b8dc36c6c1b4d9b0db06cd68d9ce0d6c6d86ad359ac06e3a72dc0d9b61b835b1b35874e8d5acd407786e1b0d9b1ce3b4760770dc3d1b06b4d5ca3669d3670e68359729d8bc46d8db0d99b351ad8035cd8de0d9c1ad363726c36b46ad35a0d9cc6b46b39c6c3671ce37000
  decide +kernel

theorem part_lllllrrrlrrrrrllllrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.r.r.r (by decide +kernel) part_lllllrrrlrrrrrllllrrrrl part_lllllrrrlrrrrrllllrrrrr

theorem part_lllllrrrlrrrrrllllrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lllllrrrlrrrrrllllrrrl part_lllllrrrlrrrrrllllrrrr

theorem part_lllllrrrlrrrrrllllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lllllrrrlrrrrrllllrrl part_lllllrrrlrrrrrllllrrr

theorem part_lllllrrrlrrrrrllllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.r (by decide +kernel) part_lllllrrrlrrrrrllllrl part_lllllrrrlrrrrrllllrr

theorem part_lllllrrrlrrrrrllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.l (by decide +kernel) part_lllllrrrlrrrrrlllll part_lllllrrrlrrrrrllllr

theorem part_lllllrrrlrrrrrlllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1dc6365cdb0dc0f272dc6e8e8703e2ad46ab4e9b61ba199b8e2874b72b4703671baa3a0e6e1e1b8da6b60db81b68d9cc39b439ccd987638eb61e076367301e371c37236c6cd6c3687371c0f1ad86d366b0dcc1b8db470768d9cc366c6b4d6686cda6d039b46d366c36c01cd6c3c333c6535b1b358735b078e1b86d68f0d30d9ac6acd59a86b6399b306e3878e1ad366b0e6d83931ad359a39999ac738ce3560d9b31acd8d5a6c0db1ae61cda0e9ad86e4366b1ad35686b4d9b30738e1ce03959b38ce51d1b9c368d369c639c6b635b06e706e386e70d8e435b3406b98d99cda360ed26e4b66e386d80d572ad1ba38ad4da6cd86d68666d8e321d2d56ce3351d00
  decide +kernel

theorem part_lllllrrrlrrrrrlllrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b32db86d6361b90ddd06e8e760ee81b361d66a366c738d86b359b039d356c39d803e38e49cb93b12ec6ad873b06d68d879c3b0f1c03572b46ce2d36c6c5b38873572b40
  decide +kernel
