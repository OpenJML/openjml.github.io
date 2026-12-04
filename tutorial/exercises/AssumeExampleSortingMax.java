// openjml --esc AssumeExampleSortingMax.java
public class AssumeExampleSortingMax {
    public int sortFindMax(int[] a) {
        //@ assume a != null; // implicit in JML
        // first assume below
        int max;

        for (int i = 0; i < a.length-1; i++) {
            for (int j = i+1; j < a.length; j++) {
                if (a[i] > a[j]) {
                    int temp = a[i];
                    a[i] = a[j];
                    a[j] = temp;
                }
            }
        }

        max = a[a.length-1];
        //@ assert (\exists int m; 0 < m < a.length; a[m] <= max);
        //@ assert (\forall int k; 0 < k < a.length; a[k-1] <= a[k]);
        return max;
    }
}
